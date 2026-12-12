import Std

namespace Near

/-- Euclid's characterization of primes, with the lower bound explicit. -/
def Prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ x y : Nat, p ∣ x * y → p ∣ x ∨ p ∣ y

/-- The sum of the powers of p with exponents from 0 through e. -/
def geom (p e : Nat) := Nat.fold e (fun i _ s => s + p^(i+1)) 1

@[simp]
theorem geomZero (p : Nat) : geom p 0 = 1 := rfl

theorem geomSucc (p e : Nat) : geom p (e+1) = geom p e + p^(e+1) := rfl

/-- For positive n the list enumerates exactly its positive divisors, each once. -/
def IsSigma (n s : Nat) : Prop :=
  ∃ ds : List Nat, ds.Nodup ∧ (∀ d, d ∈ ds ↔ d ∣ n) ∧ ds.sum = s

/-- At most k distinct prime divisors. A covering list may contain extra entries. -/
def OmegaLE (n k : Nat) : Prop :=
  ∃ ps : List Nat, ps.length ≤ k ∧ ∀ p, Prime p → p ∣ n → p ∈ ps

def val (l : List (Nat × Nat)) : Nat := (l.map fun z => z.1 ^ z.2).prod

def sig (l : List (Nat × Nat)) : Nat := (l.map fun z => geom z.1 z.2).prod

def Good (l : List (Nat × Nat)) : Prop :=
  (l.map Prod.fst).Nodup ∧ ∀ z ∈ l, Prime z.1 ∧ 0 < z.2

theorem geom_id (p e : Nat) (hp : 2 ≤ p) :
    geom p e * (p - 1) + 1 = p ^ e * p := by
  induction e with
  | zero => simp; omega
  | succ e ih =>
    rw [geomSucc, Nat.add_mul, Nat.add_right_comm, ih, Nat.pow_succ, Nat.mul_sub, Nat.mul_one]
    have := Nat.le_mul_of_pos_right (p ^ e * p) (show 0 < p by omega)
    omega

theorem geom_ge (p e : Nat) : p ^ e ≤ geom p e := by
  cases e with
  | zero => simp
  | succ e => rw [geomSucc]; omega

theorem geom_pos (p e : Nat) : 0 < geom p e := by
  induction e with
  | zero => simp
  | succ e ih => rw [geomSucc]; omega

theorem geom_gt (p e : Nat) (he : 0 < e) : p ^ e < geom p e := by
  cases e with
  | zero => omega
  | succ e => rw [geomSucc]; have := geom_pos p e; omega

theorem Prime.eq_of_dvd {p q : Nat} (hp : Prime p) (hq : Prime q) (h : p ∣ q) :
    p = q := by
  obtain ⟨x, hx⟩ := h
  have h₁ := hp.1
  have h₂ := hq.1
  rcases hq.2 p x (hx ▸ Nat.dvd_refl q) with hqp | hqx
  · exact Nat.dvd_antisymm ⟨x, hx⟩ hqp
  · have hx0 : 0 < x := by
      apply Classical.byContradiction
      intro h
      rw [Nat.eq_zero_of_not_pos h, Nat.mul_zero] at hx
      omega
    have := Nat.le_of_dvd hx0 hqx
    have := Nat.mul_le_mul_right x h₁
    omega

end Near
