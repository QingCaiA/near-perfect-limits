import Near.Basic

namespace Near

abbrev Factors := List (Nat × Nat)
def top (l : Factors) := (l.map Prod.fst).prod
def bot (l : Factors) := (l.map fun z => z.1 - 1).prod
def Valid (l : Factors) := ∀ z ∈ l, Prime z.1 ∧ 0 < z.2
end Near
