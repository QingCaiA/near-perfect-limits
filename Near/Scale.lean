import Near.Quotient

namespace Near

private theorem geom_tail {p q e : Nat} (hpq : p ≤ q) (hq : 2 ≤ q) :
    p*geom q e < p*q^e + geom q e := by
  have h := geom_id q e hq
  have hh := Nat.mul_le_mul_right (geom q e - q^e) hpq
  rw [Nat.mul_sub,Nat.mul_sub] at hh
  have h1 := Nat.mul_le_mul_left p (geom_ge q e)
  have h2 := Nat.mul_le_mul_left q (geom_ge q e)
  have h3 : q * geom q e = (q-1)*geom q e + geom q e := by
    rw [← Nat.succ_mul,show (q-1).succ=q by omega]
  rw [Nat.mul_comm (geom _ _), Nat.mul_comm (q^e)] at h
  omega

/-- A finite-product union bound, with a strict inequality when nonempty. -/
theorem union_bound {l : Factors} {p : Nat} (hv : Valid l) (hne : l ≠ [])
    (hl : ∀ z ∈ l, p ≤ z.1) :
    p*sig l < p*val l + l.length*sig l := by
  induction l with
  | nil => contradiction
  | cons z l ih =>
    have vt : Valid l := fun w hw => hv w (by simp [hw])
    have hpos := Nat.lt_of_lt_of_le (val_pos' vt) (val_le_sig l)
    have htail : p*sig l ≤ p*val l + l.length*sig l := by
      by_cases h : l = []
      · simp [h,sig,val]
      exact Nat.le_of_lt (ih vt h fun w hw => hl w (by simp [hw]))
    have h1 := Nat.mul_lt_mul_of_pos_right (geom_tail (e := z.2)
      (hl z (by simp)) (hv z (by simp)).1.1) hpos
    have h2 := Nat.mul_le_mul_left (z.1^z.2) htail
    have h3 := Nat.mul_le_mul_right (l.length*sig l) (geom_ge z.1 z.2)
    change p*(geom z.1 z.2 * sig l) < p*(z.1^z.2 * val l) +
      (l.length+1)*(geom z.1 z.2*sig l)
    calc
      _ = (p*geom z.1 z.2)*sig l := by ac_rfl
      _ < _ := h1
      _ = z.1^z.2 * (p*sig l) + geom z.1 z.2 * sig l := by rw [Nat.add_mul]; ac_rfl
      _ ≤ _ := Nat.add_le_add_right h2 _
      _ ≤ _ := by
        rw [Nat.mul_add, Nat.add_mul (l.length), Nat.one_mul,← Nat.add_assoc]
        apply Nat.add_le_add_right
        rw [Nat.mul_left_comm _ p,Nat.mul_left_comm l.length (geom _ _)]
        exact Nat.add_le_add_left h3 _

theorem odd_part_nontrivial {n d a m : Nat} (hw : Witness n d)
    (he : n = 2^a*m) : 1 < m := by
  have hn := Nat.lt_trans hw.1 hw.2.1
  have hh := hw.1
  by_cases h0 : m = 0
  · simp [he,h0] at hn
  by_cases h : m = 1
  · rw [h,Nat.mul_one] at he
    have h1 : IsSigma 1 1 := sigma_good (l := []) (by simp [Good])
    have h2 := sigma_mul_power a primeTwo (by decide) h1
    rw [Nat.mul_one, Nat.mul_one, ← he] at h2
    have := hw.2.2.2.unique h2
    have := geom_id 2 a (by decide)
    omega
  omega

def LeastPrime (m p : Nat) := Prime p ∧ p ∣ m ∧ ∀ q, Prime q → q ∣ m → p ≤ q

theorem least_exists {m : Nat} (hm : 1 < m) : ∃ p, LeastPrime m p := by
  obtain ⟨q,hq,dq⟩ := prime_factor hm
  induction q using Nat.strongRecOn with
  | ind q ih =>
    by_cases h : ∃ p, Prime p ∧ p ∣ m ∧ p < q
    · obtain ⟨p,hp,hpm,hpq⟩ := h
      exact ih p hpq hp hpm
    exact ⟨q,hq,dq,fun p hp hpm => Nat.le_of_not_lt (fun hl => h ⟨p,hp,hpm,hl⟩)⟩

private theorem upper_transfer {p k D U A t m : Nat}
    (hd : 2 ≤ D) (hg : A+1 = 2*U) (eq : A*t*D = U*m*(2*D+1))
    (bound : p*t < p*m+k*t) : (D+U)*p < k*(U*(2*D+1)) := by
  have diff : A * D + (D+U) = U*(2*D+1) := by
    calc
      _ = (A+1)*D+U := by grind
      _ = _ := by rw [hg]; grind
  have b := Nat.mul_lt_mul_of_pos_left bound (Nat.mul_pos
    (by omega : 0 < A) (by omega : 0 < D))
  have h1 : A*D*(p*t) = A*D*(p*m) + (D+U)*p*m := by
    calc
      _ = (A*t*D)*p := by ac_rfl
      _ = U*(2*D+1)*(p*m) := by rw [eq]; ac_rfl
      _ = _ := by rw [← diff,Nat.add_mul]; ac_rfl
  have h2 : A*D*(k*t) = k*(U*(2*D+1))*m := by
    calc
      _ = (A*t*D)*k := by ac_rfl
      _ = _ := by rw [eq]; ac_rfl
  rw [h1,Nat.mul_add,h2] at b
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_add_lt_add_left b)

/-- Sharp on the lower side when the odd part is prime.
Here k counts the distinct primes of m, not those of n. -/
theorem scale_bounds {n d a m p k : Nat} (hw : Witness n d) (he : n = 2^a*m)
    (ho : ¬ 2 ∣ m) (hp : LeastPrime m p) (hk : OmegaLE m k) :
    (2*2^a-1)*(n/d) ≤ (n/d+2^a)*p ∧
    (n/d+2^a)*p < k*(2^a*(2*(n/d)+1)) := by
  have hm : 0 < m := Nat.lt_trans (by decide) (odd_part_nontrivial hw he)
  refine ⟨odd_divisor_bound hw he ho hp.1.1 hp.2.1, ?_⟩
  obtain ⟨t,ht⟩ := sigma_exists hm
  have hs : 2*n+d = geom 2 a * t :=
    hw.2.2.2.unique (he.symm ▸ sigma_mul_power a primeTwo ho ht)
  have eq : geom 2 a * t * (n/d) = 2^a*m*(2*(n/d)+1) := by
    rw [← hs,← he]
    exact (witness_ratio hw).2.2
  apply upper_transfer (witness_ratio hw).1 _ eq
  · obtain ⟨l,hl,hlen,hv,hsig⟩ := factor hm ht hk
    have hn : l ≠ [] := by
      intro e
      rw [e] at hv
      change 1 = m at hv
      have := odd_part_nontrivial hw he
      omega
    have low : ∀ z ∈ l, p ≤ z.1 := by
      intro z hz
      have h := mem_divides hl (List.mem_map_of_mem (f := Prod.fst) hz)
      exact hp.2.2 _ h.1 (hv ▸ h.2)
    rw [← hv,← hsig]
    exact Nat.lt_of_lt_of_le (union_bound hl.2 hn low) (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ hlen) _)
  · have := geom_id 2 a (by decide)
    omega

theorem lower_equality {n d a m p : Nat} (hw : Witness n d) (he : n = 2^a*m)
    (ho : ¬ 2 ∣ m) (hp : LeastPrime m p) :
    (2*2^a-1)*(n/d) = (n/d+2^a)*p ↔ m = p := by
  let U := 2^a
  let D := n/d
  have hm : 0 < m := Nat.lt_trans (by decide) (odd_part_nontrivial hw he)
  have hd : 2 ≤ D := (witness_ratio hw).1
  obtain ⟨t,ht⟩ := sigma_exists hm
  have hs : 2*n+d = geom 2 a * t :=
    hw.2.2.2.unique (he.symm ▸ sigma_mul_power a primeTwo ho ht)
  have hg : geom 2 a + 1 = 2*U := by
    have := geom_id 2 a (by decide)
    unfold U
    omega
  have eq : geom 2 a * t * D = U*m*(2*D+1) := by
    rw [← hs,show U*m=n from he.symm]
    exact (witness_ratio hw).2.2
  have diff : geom 2 a * D + (D+U) = U*(2*D+1) := by
    calc
      _ = (geom 2 a+1)*D+U := by grind
      _ = _ := by rw [hg]; grind
  have h : (geom 2 a*D)*(p*t) = (geom 2 a*D)*(p*m) + (D+U)*p*m := by
    calc
      _ = (geom 2 a*t*D)*p := by ac_rfl
      _ = U*(2*D+1)*(p*m) := by rw [eq]; ac_rfl
      _ = _ := by rw [← diff,Nat.add_mul]; ac_rfl
  change (2*U-1)*D = (D+U)*p ↔ m = p
  rw [← hg,Nat.add_sub_cancel]
  constructor
  · intro h0
    apply two_divisors hm hp.1.1 hp.2.1 ht
    apply Nat.mul_left_cancel (Nat.mul_pos (geom_pos 2 a) (by omega : 0 < D))
    rw [h,← h0,Nat.add_mul p 1,Nat.one_mul,Nat.mul_add]
  · intro e
    have h0 : t = p+1 := by
      rw [e] at ht
      have h1 : IsSigma 1 1 := sigma_good (l := []) (by simp [Good])
      have nd : ¬ p ∣ 1 := by have := hp.1.1; simp [Nat.dvd_one]; omega
      have h2 := sigma_mul_power 1 hp.1 nd h1
      simp [geomSucc,Nat.add_comm] at h2
      exact ht.unique h2
    rw [e,h0,Nat.mul_add p,Nat.mul_one,Nat.mul_add (geom _ _ * D)] at h
    exact Nat.mul_right_cancel (by have := hp.1.1; omega : 0 < p) (Nat.add_left_cancel h)

theorem scale_interval {n d a m p k : Nat} (hw : Witness n d) (he : n = 2^a*m)
    (ho : ¬ 2 ∣ m) (hp : LeastPrime m p) (hk : OmegaLE m k) :
    min (n/d) (2^a) ≤ p ∧ p < k * min (2*(n/d)+1) (2*2^a) := by
  obtain ⟨low,up⟩ := scale_bounds hw he ho hp hk
  let U := 2^a
  let D := n/d
  have hu : 0 < U := Nat.two_pow_pos _
  have hd : 2 ≤ D := (witness_ratio hw).1
  change (2*U-1)*D ≤ (D+U)*p at low
  change (D+U)*p < k*(U*(2*D+1)) at up
  change min D U ≤ p ∧ p < k * min (2*D+1) (2*U)
  constructor
  · by_cases h : D ≤ U
    · have np : p ≠ 2 := by intro e; exact ho (e ▸ hp.2.1)
      have pn : p ∣ n := by rw [he]; exact Nat.dvd_mul_left_of_dvd hp.2.1 _
      exact Nat.le_trans (Nat.min_le_left _ _) (short_prime hw he ho h hp.1 np pn)
    apply Nat.le_trans (Nat.min_le_right _ _)
    apply Classical.byContradiction
    intro hn
    have h1 := Nat.mul_le_mul_left (D+U) (show p+1 ≤ U by omega)
    rw [Nat.mul_add,Nat.mul_one,Nat.add_mul D U U,Nat.mul_comm D U] at h1
    have h2 := Nat.mul_le_mul_right U (by omega : U ≤ D)
    rw [Nat.mul_comm D U] at h2
    have h3 : (2*U-1)*D + D = U*D + U*D := by
      rw [← Nat.succ_mul,show (2*U-1).succ = 2*U by omega,Nat.mul_assoc,Nat.two_mul]
    omega
  · apply Nat.lt_of_mul_lt_mul_left (a := D+U)
    apply Nat.lt_of_lt_of_le up
    rw [Nat.mul_left_comm (D+U)]
    apply Nat.mul_le_mul_left
    rcases Nat.le_total (2*D+1) (2*U) with h | h
    · rw [Nat.min_eq_left h]
      exact Nat.mul_le_mul_right _ (by omega)
    · rw [Nat.min_eq_right h,Nat.mul_comm (D+U),Nat.mul_assoc,Nat.mul_left_comm 2 U]
      exact Nat.mul_le_mul_left _ (by omega)

end Near
