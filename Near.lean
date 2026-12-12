import Near.Scale

/-!
Entry points for the finiteness problem of Ren and Chen.
All finiteness statements use an upper bound on the natural numbers n.
-/
namespace Near

theorem twoPart_bound (k B : Nat) {n d a m : Nat} (hw : Witness n d)
    (hk : OmegaLE n k) (he : n = 2^a*m) (ho : ¬ 2 ∣ m)
    (hb : 2^a ≤ B) : n ≤ cap k B := by
  apply Nat.le_of_not_lt
  intro hn
  obtain ⟨c,hc,hcn⟩ := (escape k B hw hk hn).2.1
  have hac : a+1 ≤ c := by
    by_cases h : c ≤ a
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) h
      omega
    omega
  have hd := Nat.dvd_trans (Nat.pow_dvd_pow 2 hac) hcn
  rw [he, Nat.pow_succ] at hd
  exact ho (Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos a) hd)

theorem bounded_exponent (k A : Nat) {n d : Nat} (hw : Witness n d)
    (hk : OmegaLE n k) (hb : ¬ 2^(A+1) ∣ n) : n ≤ cap k (2^A) := by
  apply Nat.le_of_not_lt
  intro hn
  obtain ⟨c,hc,hcn⟩ := (escape k (2^A) hw hk hn).2.1
  have hac : A+1 ≤ c := by
    by_cases h : c ≤ A
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) h
      omega
    omega
  exact hb (Nat.dvd_trans (Nat.pow_dvd_pow 2 hac) hcn)

theorem odd_bound (k : Nat) {n d : Nat} (hw : Witness n d)
    (hk : OmegaLE n k) (ho : ¬ 2 ∣ n) : n ≤ cap k 1 :=
  bounded_exponent k 0 hw hk ho

theorem quotient_bound (k B : Nat) {n d : Nat} (hw : Witness n d)
    (hk : OmegaLE n k) (hb : n/d ≤ B) : n ≤ cap k B :=
  Nat.le_of_not_lt fun hn => Nat.not_lt_of_le hb (escape k B hw hk hn).1

theorem odd_prime_bound (k B : Nat) {n d p : Nat} (hw : Witness n d)
    (hk : OmegaLE n k) (hp : Prime p) (hne : p ≠ 2) (hpn : p ∣ n)
    (hb : p ≤ B) : n ≤ cap k B :=
  Nat.le_of_not_lt fun hn => Nat.not_lt_of_le hb ((escape k B hw hk hn).2.2 p hp hpn hne)

def OmegaEq (n k : Nat) := OmegaLE n k ∧ ∀ j, OmegaLE n j → k ≤ j

/-- The exact fixed-k assertion, without a bound on any prime or exponent. -/
def RenChen (k : Nat) := ∃ N : Nat, ∀ n d, Witness n d → OmegaEq n k → n ≤ N

/-- The two remaining alternatives above the cutoff. -/
def Region (n d B : Nat) :=
  B < n/d ∧ (∀ p, Prime p → p ∣ n → p ≠ 2 → B < p) ∧
  ∃ a m, n = 2^a*m ∧ ¬ 2 ∣ m ∧ B < 2^a ∧
    (2^a < n/d ∨ (n/d ≤ 2^a ∧ (∃ j : Nat, n/d = 2^j) ∧ n.Coprime (2*(n/d)+1)))

theorem remaining {k B n d : Nat} (hk : 3 ≤ k) (hb : 2 ≤ B) (hw : Witness n d)
    (ho : OmegaEq n k) (hn : cap k B < n) : Region n d B := by
  obtain ⟨hd,_,hp⟩ := escape k B hw ho.1 hn
  obtain ⟨a,m,he,_,hm⟩ := extract_power primeTwo (Nat.lt_trans hw.1 hw.2.1)
  refine ⟨hd,hp,a,m,he,hm,?_,?_⟩
  · exact Nat.lt_of_not_ge (fun h => Nat.not_le_of_lt hn (twoPart_bound k B hw ho.1 he hm h))
  by_cases h : n/d ≤ 2^a
  · refine Or.inr ⟨h,?_,?_⟩
    · rcases short_classification hw he hm h with hj|hj
      · exact hj
      have h2 : OmegaLE n 2 := by
        refine ⟨[2,m],by simp,?_⟩
        intro p hpp hpn
        rw [he] at hpn
        rcases hpp.2 _ _ hpn with h1|h1
        · simp [hpp.eq_of_dvd primeTwo (prime_of_power hpp h1)]
        · simp [hpp.eq_of_dvd hj.1 h1]
      have := ho.2 2 h2
      omega
    · apply Classical.byContradiction
      intro hc
      have := ((overlap_iff hw he hm h).mp hc).1
      omega
  exact Or.inl (by omega)

theorem reduction (k B : Nat) (hk : 3 ≤ k) (hb : 2 ≤ B) :
    RenChen k ↔ ∃ N : Nat, ∀ n d, Witness n d → OmegaEq n k → Region n d B → n ≤ N := by
  constructor
  · rintro ⟨N,h⟩
    exact ⟨N,fun n d hw he _ => h n d hw he⟩
  · rintro ⟨N,h⟩
    refine ⟨max N (cap k B),?_⟩
    intro n d hw he
    by_cases hn : cap k B < n
    · have := h n d hw he (remaining hk hb hw he hn)
      omega
    omega

end Near
