{-# OPTIONS --safe #-}

-- From an index test at level α to a family of opens for every bound, for
-- every numbering with the interface, every presentation with a normal form
-- and every reading of tests with the tracking of Tracking. The proof is that
-- of level ω: one switching procedure per strategy over the candidates of the
-- bound, its records, and an open for every finite choice of records, at the
-- rank the block code scores it, carried back to the presentation.
open import Shared.Difference.Omega.Numbering using (Numbering)
open import Shared.Difference.Levels.Presentation using (Presentation; module Level)
import Shared.Difference.Levels.Form as Form
import Shared.Difference.Levels.Tracking as Tracking

module Shared.Difference.Levels.Forward (N : Numbering) (P : Presentation)
  (F : Form.Normal P) (Tr : Tracking.Tracking N P (Form.Normal.slot F)) where

open Numbering N hiding (fix; fixed)
open Presentation P hiding (encode; decode)
open Level P using (Correct)
open Form.Normal F
open Tracking.Tracking Tr
open Tracking N P using (Lower; slotOf)
open import Shared.Difference.Blocks using (module Codes)
open import Shared.Difference.Finite
open import Shared.Difference.Translation using (module Slice)
open import Shared.Difference.Levels.Search using (module Searches; bounded; bounded-toℕ)
open import Shared.Difference.Omega.Programs using (Tree; _·_; num; nat; decode; left; right; locate)
open import Shared.Difference.Omega.Arrays using (Contains; encode; get; get-encode; flatten; pack; unpack; all)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin; zero; suc; toℕ; fromℕ<)
open import Data.Fin.Properties using (toℕ<n; toℕ-fromℕ<)
open import Data.List using (List; length; lookup)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _≤_)
import Data.Nat as ℕ
open import Data.Product using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Nullary.Decidable using (_×?_)

-- A rank with a finite list of demands, read as the basic open ⋂_{u∈F} B_u.
Event = Rank × List Obs
Stream = Tree → Maybe Event

Covers : Stream → Point → Rank → Set
Covers emit E β = ∃ λ z → ∃ λ F → emit z ≡ just (β , F) × Contains E F

module Machine (p : Tester) (n : ℕ) (candidate : Fin n → Code) where
  module A = Form.At (at n)
  open Slice A.code top using (module T; module Run; Strategy)
  module S = Searches.Search A.search

  Ranks = Codes.Code.Rank A.code

  lift : Maybe Rank → T.Rank
  lift nothing = inj₂ tt
  lift (just r) = inj₁ (A.up r)

  pick : Strategy → Fin (suc slots) → Fin n
  pick (i , s) zero = i
  pick (i , s) (suc k) = A.choose s k

  picked : ∀ s t → T.source s (lift t) ≡ pick s (slotOf slot t)
  picked (i , s) nothing = refl
  picked (i , s) (just r) = A.chosen s r

  table : Strategy → Fin (suc slots) → Code
  table s k = candidate (pick s k)

  -- The switching procedure of a strategy.
  index : Strategy → Code
  index s = fix p (table s)

  rank : Strategy → ℕ → T.Rank
  rank s k = lift (track p (index s) k)

  begins : ∀ s → rank s 0 ≡ inj₂ tt
  begins s = cong lift (start p (index s))

  lower : ∀ a b → Lower a b → T._≺_ (lift a) (lift b)
  lower (just r) (just q) lt = A.up-mono lt
  lower (just r) nothing _ = tt

  moves : ∀ s k → rank s (suc k) ≡ rank s k ⊎ T._≺_ (rank s (suc k)) (rank s k)
  moves s k with step p (index s) k
  ... | inj₁ same = inj₁ (cong lift same)
  ... | inj₂ low = inj₂ (lower (track p (index s) (suc k)) (track p (index s) k) low)

  out : Fin n → ℕ → Obs → Set
  out i = Out (candidate i)

  drop′ : Strategy → ℕ → Set
  drop′ _ zero = ⊤
  drop′ s (suc k) = T._≺_ (rank s (suc k)) (rank s k)

  -- Finite certificates: a strategy's initial candidate, the way to the
  -- block, and for every cell the stage of a record.
  inside : T.Rank → Ranks → Ranks
  inside (inj₁ r) _ = r
  inside (inj₂ _) d = d

  Inside : S.Way → T.Rank → Set
  Inside w (inj₁ r) = S.Fits w r
  Inside w (inj₂ _) = ⊥

  record Ticket : Set where
    constructor ticket
    field
      initial : Fin n
      way : S.Way
      time : ⟦ S.cells way ⟧ → ℕ

    key : ⟦ S.cells way ⟧ → Strategy
    key j = initial , S.key way j

    reached : ⟦ S.cells way ⟧ → T.Rank
    reached j = rank (key j) (time j)

    request : ⟦ S.cells way ⟧ → Ranks
    request j = inside (reached j) (S.fallback way)

    source : ⟦ S.cells way ⟧ → ℕ → Fin n
    source j k = T.source (key j) (rank (key j) k)

    drop : ⟦ S.cells way ⟧ → ℕ → Set
    drop j = drop′ (key j)

    valid : Set
    valid = ∀ j → drop j (time j) × Inside way (reached j)

    result : Ranks
    result = S.result way request

    prefix : ⟦ S.cells way ⟧ → ℕ → List Obs
    prefix j k = flatten (axis k) λ s → history (candidate (source j (toℕ s))) (toℕ s)

    required : List Obs
    required = flatten (S.cells way) λ j → prefix j (time j)

  less? : ∀ a b → Dec (T._≺_ (lift a) (lift b))
  less? nothing nothing = no λ ()
  less? nothing (just _) = no λ ()
  less? (just r) nothing = yes tt
  less? (just r) (just q) with r <? q
  ... | yes lt = yes (A.up-mono lt)
  ... | no ne = no λ lt → ne (A.up-reflects lt)

  drop? : ∀ s k → Dec (drop′ s k)
  drop? s zero = yes tt
  drop? s (suc k) = less? (track p (index s) (suc k)) (track p (index s) k)

  inside? : ∀ w r → Dec (Inside w r)
  inside? w (inj₁ r) = S.fits? w r
  inside? w (inj₂ _) = no λ ()

  valid? : ∀ w → Dec (Ticket.valid w)
  valid? w = all (S.cells (Ticket.way w)) λ j →
    drop? (Ticket.key w j) (Ticket.time w j) ×? inside? (Ticket.way w) (Ticket.reached w j)

  -- Certificates as trees.
  encodeTicket : Ticket → Tree
  encodeTicket (ticket i w ts) = num (toℕ i) · (S.route w · encode (S.cells w) (λ j → num (ts j)))

  assemble : Maybe (Fin n) → Maybe S.Way → Tree → Maybe Ticket
  assemble (just i) (just w) z = just (ticket i w (λ j → nat (get (S.cells w) z j)))
  assemble _ _ _ = nothing

  decodeTicket : Tree → Maybe Ticket
  decodeTicket z = assemble (bounded n (nat (left z))) (S.way (left (right z))) (right (right z))

  decodes : ∀ i w ts → decodeTicket (encodeTicket (ticket i w ts)) ≡
    just (ticket i w (λ j → nat (get (S.cells w) (encode (S.cells w) (λ j → num (ts j))) j)))
  decodes i w ts rewrite decode (toℕ i) | bounded-toℕ i | S.routed w = refl

  times : ∀ w (ts : ⟦ S.cells w ⟧ → ℕ) j → nat (get (S.cells w) (encode (S.cells w) (λ j → num (ts j))) j) ≡ ts j
  times w ts j rewrite get-encode (S.cells w) (λ j → num (ts j)) j = decode (ts j)

  offer : Maybe Ticket → Maybe Event
  offer nothing = nothing
  offer (just w) with valid? w
  ... | yes _ = just (A.down (Ticket.result w) , Ticket.required w)
  ... | no _ = nothing

  -- Every certificate is tried; the valid ones give their score and demands.
  emit : Stream
  emit z = offer (decodeTicket z)

  module Given (E : Point) (d : Fin n) (t : Fin 2) where
    module R = Run out E (λ i → grows (candidate i)) rank begins moves d t

    emitted : ∀ s k x → R.At.emit s k x → W (index s) x
    emitted s k x seen = proj₂ (fixed p (table s) x)
      (k , subst (λ c → x ∈ history (candidate c) k) (picked s (track p (index s) k)) seen)

    exhaustive : ∀ s x → W (index s) x → ∃ λ k → R.At.emit s k x
    exhaustive s x w with proj₁ (fixed p (table s) x) w
    ... | k , seen = k , subst (λ c → x ∈ history (candidate c) k) (sym (picked s (track p (index s) k))) seen

    test : Code → Ranks → Set
    test e r′ = ∃ λ r → A.up r ≡ r′ × Hits p e r

    real : ∀ s k r′ → rank s k ≡ inj₁ r′ → test (index s) r′
    real s k r′ eq with track p (index s) k in found | eq
    ... | just r | refl = r , refl , genuine p (index s) k r found
    ... | nothing | ()

    fair : ∀ s q′ → test (index s) q′ → ∃ λ j → ∀ k → j ≤ k → T._≺_ (inj₁ q′) (rank s k) → ⊥
    fair s .(A.up q) (q , refl , hit) with settles p (index s) q hit
    ... | j , after = j , later
      where
        later : ∀ k → j ≤ k → T._≺_ (inj₁ (A.up q)) (rank s k) → ⊥
        later k le lt with after k le
        ... | m , eq , notBelow =
          notBelow (A.up-reflects (subst (λ x → T._≺_ (inj₁ (A.up q)) (lift x)) eq lt))

    module Indices = R.Indices index W test emitted exhaustive real fair

    compatible : ∀ w j → Contains E (Ticket.prefix w j (Ticket.time w j)) →
      R.At.Compatible (Ticket.key w j) (Ticket.time w j)
    compatible w j seen {k} {x} lt member =
      subst (λ k′ → Contains E (history (candidate (Ticket.source w j k′)) k′)) (toℕ-fromℕ< lt)
        (unpack (axis (Ticket.time w j))
          {f = λ s → history (candidate (Ticket.source w j (toℕ s))) (toℕ s)} seen (fromℕ< lt))
        x member

    make : ∀ s k → R.At.Compatible s k → drop′ s k → R.At.Record s k
    make s zero prefix _ = prefix
    make s (suc _) prefix lt = prefix , lt

    fitting : ∀ w r → Inside w r → S.Fits w (inside r (S.fallback w)) × r ≡ inj₁ (inside r (S.fallback w))
    fitting w (inj₁ r) fit = fit , refl

    from-ticket : ∀ w → Ticket.valid w → Contains E (Ticket.required w) → R.Hit (Ticket.result w)
    from-ticket w ok seen = Ticket.initial w ,
      S.write (λ s q → R.Seen (Ticket.initial w , s) (inj₁ q)) (Ticket.way w) (Ticket.request w) each
      where
        each : ∀ j → S.Fits (Ticket.way w) (Ticket.request w j) ×
          R.Seen (Ticket.key w j) (inj₁ (Ticket.request w j))
        each j =
          let fit , eq = fitting (Ticket.way w) (Ticket.reached w j) (proj₂ (ok j))
          in fit , Ticket.time w j ,
            make (Ticket.key w j) (Ticket.time w j)
              (compatible w j (unpack (S.cells (Ticket.way w))
                {f = λ l → Ticket.prefix w l (Ticket.time w l)} seen j)) (proj₁ (ok j)) , eq

    record-drop : ∀ s k → R.At.Record s k → drop′ s k × R.At.Compatible s k
    record-drop s zero r = tt , r
    record-drop s (suc k) (c , lt) = lt , c

    to-ticket : ∀ r → R.Hit r → ∃ λ w → Ticket.result w ≡ r × Ticket.valid w × Contains E (Ticket.required w)
    to-ticket r (i , hit) with S.read (λ s q → R.Seen (i , s) (inj₁ q)) r hit
    ... | way , f , ok , eq = w , trans (S.same way requested) eq , valid , needs
      where
        w = ticket i way (λ j → proj₁ (proj₂ (ok j)))

        landed : ∀ j → Ticket.reached w j ≡ inj₁ (f j)
        landed j = proj₂ (proj₂ (proj₂ (ok j)))

        requested : ∀ j → Ticket.request w j ≡ f j
        requested j = cong (λ x → inside x (S.fallback way)) (landed j)

        info : ∀ j → drop′ (Ticket.key w j) (Ticket.time w j) × R.At.Compatible (Ticket.key w j) (Ticket.time w j)
        info j = record-drop (Ticket.key w j) (Ticket.time w j) (proj₁ (proj₂ (proj₂ (ok j))))

        valid : Ticket.valid w
        valid j = proj₁ (info j) , subst (Inside way) (sym (landed j)) (proj₁ (ok j))

        needs : Contains E (Ticket.required w)
        needs = pack (S.cells way) {f = λ j → Ticket.prefix w j (Ticket.time w j)} λ j →
          pack (axis (Ticket.time w j))
            {f = λ s → history (candidate (Ticket.source w j (toℕ s))) (toℕ s)}
            λ s x member → proj₂ (info j) (toℕ<n s) member

    sound : ∀ β → Covers emit E β → ∃ λ r → A.down r ≡ β × R.Hit r
    sound β (z , F , eq , seen) = go (decodeTicket z) β F eq seen
      where
        go : ∀ m β F → offer m ≡ just (β , F) → Contains E F → ∃ λ r → A.down r ≡ β × R.Hit r
        go nothing β F () _
        go (just w) β F eq′ seen′ with valid? w | eq′
        ... | yes ok | refl = Ticket.result w , refl , from-ticket w ok seen′
        ... | no _ | ()

    complete : ∀ r → R.Hit r → Covers emit E (A.down r)
    complete r hit with to-ticket r hit
    ... | ticket i w ts , same , ok , needs =
      encodeTicket (ticket i w ts) , Ticket.required w′ ,
      trans (cong offer (decodes i w ts)) (accept (subst (λ x → A.down x ≡ A.down r) (sym result′) refl)) ,
      needs′
      where
        w′ = ticket i w (λ j → nat (get (S.cells w) (encode (S.cells w) (λ j → num (ts j))) j))

        agree : ∀ j → Ticket.time w′ j ≡ ts j
        agree = times w ts

        ok′ : Ticket.valid w′
        ok′ j = subst (λ k → Ticket.drop w′ j k × Inside w (rank (i , S.key w j) k)) (sym (agree j)) (ok j)

        result′ : Ticket.result w′ ≡ r
        result′ = trans (S.same w (λ j → cong (λ k → inside (rank (i , S.key w j) k) (S.fallback w)) (agree j)))
          same

        needs′ : Contains E (Ticket.required w′)
        needs′ = pack (S.cells w) {f = λ j → Ticket.prefix w′ j (Ticket.time w′ j)} λ j →
          subst (λ k → Contains E (Ticket.prefix w′ j k)) (sym (agree j))
            (unpack (S.cells w) {f = λ j → Ticket.prefix (ticket i w ts) j (ts j)} needs j)

        accept : A.down (Ticket.result w′) ≡ A.down r →
          offer (just w′) ≡ just (A.down r , Ticket.required w′)
        accept eq with valid? w′
        ... | yes _ = cong (λ x → just (x , Ticket.required w′)) eq
        ... | no ne = ⊥-elim (ne ok′)

  module Proof (E : Point) (d : Fin n) (t : Fin 2) (actual : Names (candidate d) E)
    (valid : ∀ e → Names e E → Correct (Hits p e) t) where
    open Given E d t

    on-hit : ∀ e → Names e E → ∀ r′ → test e r′ →
      (∀ q′ → test e q′ → Codes.Code._≺_ A.code q′ r′ → ⊥) → Codes.Code.label A.code r′ ≡ t
    on-hit e name .(A.up r) (r , refl , hit) least =
      trans (A.up-label r)
        (proj₁ (valid e name) r hit (λ q found lt → least (A.up q) (q , refl , found) (A.up-mono lt)))

    on-miss : ∀ e → Names e E → (∀ q′ → test e q′ → ⊥) → top ≡ t
    on-miss e name none = proj₂ (valid e name) (λ q found → none (A.up q) (q , refl , found))

    module C = Indices.Classifier.Result on-hit on-miss
      ((λ {j} {x} seen → proj₁ actual x (j , seen)) , (λ {x} → proj₂ actual x))

    correct : Correct (Covers emit E) t
    correct = minimum , missing
      where
        minimum : ∀ β → Covers emit E β → (∀ γ → Covers emit E γ → γ < β → ⊥) → colour β ≡ t
        minimum β cov least with sound β cov
        ... | r , refl , hit = trans (A.down-label r)
          (C.least-hit r hit (λ q found lt → least (A.down q) (complete q found) (A.down-mono lt)))

        missing : (∀ γ → Covers emit E γ → ⊥) → top ≡ t
        missing none = C.no-hit (λ q found → none (A.down q) (complete q found))

-- Every certificate is tried against every candidate of length at most k.
enumerate : Tester → ℕ → Stream
enumerate p k = Machine.emit p (length (upto k)) (lookup (upto k))

forward : ∀ p k E t → Bounded k E →
  (∀ e → Names e E → Correct (Hits p e) t) → Correct (Covers (enumerate p k) E) t
forward p k E t (e , small , names) valid =
  let d , eq = locate (listed k e small)
  in Machine.Proof.correct p (length (upto k)) (lookup (upto k)) E d t
    (subst (λ x → Names x E) (sym eq) names) valid
