// The stack is shown with its top first.
export const guests = `
unit . . :
fork ?emptyPair?return
emptyPair . .

trees ?unit?grow
grow - trees . 1 0 rows !1 . :
rows ?noRows?row
noRows -
row 3 1 4 columns 3 3 rows !4
columns ?noRows?column
column 3 1 4 : : 3 3 columns !4

choose ?takeLeft?takeRight
takeLeft <
takeRight - - >
seek ?return?seekBit
seekBit 2 1 choose 2 seek !3

ring 1 > . . 4 < 4 tick !2
tick 4 2 seek 4 < choose ~ > ?final?nextTick
final < !4
nextTick : ~ > fork ~ fork ?stepR?stepL
stepR ~ 6 6 > 6 3 : 4 6 tick !7
stepL - - ~ 6 6 > 2 : 6 < : 6 > 4 6 tick !7
`;
