import Near.Local
import Near.Reduction

namespace Near

theorem primeTwo : Prime 2 := by
  obtain ⟨p,h,d⟩ := prime_factor (by decide : 2 ≤ 2)
  rw [show 2 = p from Nat.le_antisymm h.1 (Nat.le_of_dvd (by decide) d)]
  exact h

private theorem lower_divisor {m t p : Nat} (hm : 0 < m) (ht : IsSigma m t)
    (hp : 1 < p) (hpm : p ∣ m) : (p+1)*m ≤ p*t := by
  obtain ⟨w,rfl⟩ := hpm
  have hw : 0 < w := by
    apply Classical.byContradiction
    intro hn
    rw [Nat.eq_zero_of_not_pos hn,Nat.mul_zero] at hm
    omega
  obtain ⟨ds,_,hds,rfl⟩ := ht
  have h1 := (hds w).mpr (Nat.dvd_mul_left _ _)
  have h2 := (hds (p*w)).mpr (Nat.dvd_refl _)
  have hlt : w < p*w := by simpa using Nat.mul_lt_mul_of_pos_right hp hw
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp h1
  have hh : p*w ∈ l ++ r := by simpa [Nat.ne_of_gt hlt] using h2
  have le : p*w ≤ (l++r).sum := by
    obtain ⟨a,b,h⟩ := List.mem_iff_append.mp hh
    rw [h,List.sum_append,List.sum_cons]
    omega
  rw [List.sum_append] at le
  rw [Nat.mul_left_comm]
  apply Nat.mul_le_mul_left
  rw [List.sum_append,List.sum_cons,Nat.add_mul,Nat.one_mul]
  omega

/-- Keep the exact two-part U and a divisor p>1 of the odd part. -/
theorem odd_divisor_bound {n d a m p : Nat} (hw : Witness n d)
    (he : n = 2^a*m) (ho : ¬ 2 ∣ m) (hp : 1 < p) (hpm : p ∣ m) :
    (2*2^a-1)*(n/d) ≤ (n/d+2^a)*p := by
  let D := n/d
  let U := 2^a
  have hm : 0 < m := by
    by_cases h : m = 0
    · simp [h] at ho
    omega
  obtain ⟨t,ht⟩ := sigma_exists hm
  have hg : geom 2 a + 1 = 2*U := by
    have := geom_id 2 a (by decide)
    unfold U
    omega
  have hs : 2*n+d = geom 2 a * t :=
    hw.2.2.2.unique (he.symm ▸ sigma_mul_power a primeTwo ho ht)
  have eq : geom 2 a * t * D = U*m*(2*D+1) := by
    rw [← hs,show U*m = n from he.symm]
    exact (witness_ratio hw).2.2
  have hle := lower_divisor hm ht hp hpm
  have b : geom 2 a * D * (p+1) ≤ U*(2*D+1)*p := by
    apply Nat.le_of_mul_le_mul_right _ hm
    calc
      _ = geom 2 a * D * ((p+1)*m) := by ac_rfl
      _ ≤ geom 2 a * D * (p*t) := Nat.mul_le_mul_left _ hle
      _ = (geom 2 a * t * D)*p := by ac_rfl
      _ = _ := by rw [eq]; ac_rfl
  have e : U*(2*D+1)*p = geom 2 a * D * p + (D+U)*p := by
    calc
      _ = ((2*U)*D+U)*p := by grind
      _ = _ := by rw [← hg]; grind
  rw [e,Nat.mul_add,Nat.mul_one] at b
  change (2*U-1)*D ≤ (D+U)*p
  rw [← hg,Nat.add_sub_cancel]
  omega

theorem short_prime {n d a m p : Nat} (hw : Witness n d) (he : n = 2^a*m)
    (ho : ¬ 2 ∣ m) (hD : n/d ≤ 2^a) (hp : Prime p) (hne : p ≠ 2)
    (hpn : p ∣ n) : n/d ≤ p := by
  rw [he] at hpn
  have hpm := (hp.2 _ _ hpn).resolve_left (fun h => hne
    (hp.eq_of_dvd primeTwo (prime_of_power hp h)))
  have h := odd_divisor_bound hw he ho hp.1 hpm
  let U := 2^a
  let D := n/d
  change (2*U-1)*D ≤ (D+U)*p at h
  have hu : 0 < U := Nat.two_pow_pos _
  have hdu : D ≤ U := hD
  apply Classical.byContradiction
  intro hn
  have h1 := Nat.mul_le_mul_left (D+U) (show p+1 ≤ D by omega)
  rw [Nat.mul_add,Nat.mul_one, Nat.add_mul D U D] at h1
  have h2 := Nat.mul_le_mul_right D hdu
  have h3 : (2*U-1)*D + D = U*D + U*D := by
    rw [← Nat.succ_mul,show (2*U-1).succ = 2*U by omega,Nat.mul_assoc,Nat.two_mul]
  omega

theorem two_divisors {m p t : Nat} (hm : 0 < m) (hp : 1 < p) (hpm : p ∣ m)
    (ht : IsSigma m t) (eq : (p+1)*m = p*t) : m = p := by
  obtain ⟨w,rfl⟩ := hpm
  rw [Nat.mul_left_comm] at eq
  have et := Nat.mul_left_cancel (by omega : 0 < p) eq
  have hw : 0 < w := by
    by_cases h : w = 0
    · simp [h] at hm
    omega
  by_cases h : w = 1
  · simp [h]
  have hlt : w < p*w := by simpa using Nat.mul_lt_mul_of_pos_right hp hw
  obtain ⟨ds,_,hd,rfl⟩ := ht
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp ((hd w).mpr (Nat.dvd_mul_left _ _))
  have hm1 := (hd 1).mpr (Nat.one_dvd _)
  have hm2 := (hd (p*w)).mpr (Nat.dvd_refl _)
  have h1 : 1 ∈ l++r := by simpa [show 1 ≠ w by omega] using hm1
  have h2 : p*w ∈ l++r := by simpa [Nat.ne_of_gt hlt] using hm2
  obtain ⟨i,j,he⟩ := List.mem_iff_append.mp h1
  rw [he] at h2
  have h3 : p*w ∈ i++j := by simpa [show p*w ≠ 1 by omega] using h2
  obtain ⟨x,y,hxy⟩ := List.mem_iff_append.mp h3
  have ee := congrArg List.sum he
  have ff := congrArg List.sum hxy
  simp only [List.sum_append,List.sum_cons,Nat.add_mul,Nat.one_mul] at et ee ff
  omega

theorem short_classification {n d a m : Nat} (hw : Witness n d)
    (he : n = 2^a*m) (ho : ¬ 2 ∣ m) (hD : n/d ≤ 2^a) :
    (∃ j : Nat, n/d = 2^j) ∨ (Prime m ∧ n/d = m ∧ m+1 = 2^a ∧ d = 2^a) := by
  let D := n/d
  let U := 2^a
  have hd : 2 ≤ D := (witness_ratio hw).1
  obtain ⟨j,v,hj,hv,hodd⟩ := extract_power primeTwo (by omega : 0 < D)
  by_cases hv1 : v = 1
  · exact Or.inl ⟨j,by rw [hv1,Nat.mul_one] at hj; exact hj⟩
  obtain ⟨p,hp,hpv⟩ := prime_factor (show 2 ≤ v by omega)
  have np : p ≠ 2 := by intro e; exact hodd (e ▸ hpv)
  have pd : p ∣ D := hj.symm ▸ Nat.dvd_mul_left_of_dvd hpv _
  have pn := Nat.dvd_trans pd (witness_ratio hw).2.1
  have ep : D = p := Nat.le_antisymm (short_prime hw he ho hD hp np pn)
    (Nat.le_of_dvd (by omega) pd)
  rw [he] at pn
  have pm := (hp.2 _ _ pn).resolve_left (fun h => np
    (hp.eq_of_dvd primeTwo (prime_of_power hp h)))
  have bound := odd_divisor_bound hw he ho hp.1 pm
  rw [← ep] at bound
  have hu : 0 < U := Nat.two_pow_pos _
  have h1 : 2*U-1 ≤ D+U := Nat.le_of_mul_le_mul_right bound (by omega : 0 < D)
  have h2 : D ≠ U := by
    intro e
    have hdv : 2 ∣ U := head_dvd (by
      cases a with
      | zero => change D = 1 at e; omega
      | succ => omega)
    exact np ((primeTwo.eq_of_dvd hp (by rw [← ep,e]; exact hdv)).symm)
  have eu : D+1 = U := by change D ≤ U at hD; omega
  have hm : 0 < m := Nat.lt_of_lt_of_le (by omega : 0 < p)
    (by by_cases h : m = 0; · simp [h] at ho
        exact Nat.le_of_dvd (by omega) pm)
  obtain ⟨t,ht⟩ := sigma_exists hm
  have g : geom 2 a = 2*D+1 := by
    have h := geom_id 2 a (by decide)
    change geom 2 a * (2-1) + 1 = U*2 at h
    omega
  have E : (2*D+1)*t*D = U*m*(2*D+1) := by
    rw [← g]
    have hs := hw.2.2.2.unique (he.symm ▸ sigma_mul_power a primeTwo ho ht)
    rw [← hs,show U*m=n from he.symm, g]
    exact (witness_ratio hw).2.2
  rw [Nat.mul_assoc, Nat.mul_comm (U*m)] at E
  have e := Nat.mul_left_cancel (by omega : 0 < 2*D+1) E
  rw [← eu,ep,Nat.mul_comm t] at e
  have em := two_divisors hm hp.1 pm ht e.symm
  have ed : d = U := by
    apply Nat.mul_right_cancel hm
    rw [em,← ep]
    have z : d*D = n := Nat.mul_div_cancel' hw.2.2.1
    rw [z,ep,← em]; exact he
  exact Or.inr ⟨em.symm ▸ hp,ep.trans em.symm,by rw [em,← ep]; exact eu,ed⟩

/-- Any prime overlap with the reduced numerator forces it to be prime. -/
theorem overlap_prime {n d a m : Nat} (hw : Witness n d) (he : n = 2^a*m)
    (ho : ¬ 2 ∣ m) (hD : n/d ≤ 2^a) (hc : ¬n.Coprime (2*(n/d)+1)) :
    Prime (2*(n/d)+1) ∧ 2*(n/d)+1 ∣ n := by
  let D := n/d
  let c := 2*D+1
  have h0 := Nat.gcd_pos_of_pos_left c (Nat.lt_trans hw.1 hw.2.1)
  have hn : n.gcd c ≠ 1 := fun h => hc (Nat.coprime_iff_gcd_eq_one.mpr h)
  obtain ⟨p,hp,hpg⟩ := prime_factor (show 2 ≤ n.gcd c by omega)
  have hpn := Nat.dvd_trans hpg (Nat.gcd_dvd_left _ _)
  have hpc := Nat.dvd_trans hpg (Nat.gcd_dvd_right _ _)
  have np : p ≠ 2 := by unfold c at hpc; intro e; rw [e] at hpc; omega
  have hdp : D ≤ p := short_prime hw he ho hD hp np hpn
  have hd : 2 ≤ D := (witness_ratio hw).1
  obtain ⟨v,hv⟩ := hpc
  have v1 : v = 1 := by
    unfold c at hv
    by_cases hl : 3 ≤ v
    · have := Nat.mul_le_mul hdp hl
      omega
    rcases (by omega : v=0 ∨ v=1 ∨ v=2) with e|e|e
    · rw [e,Nat.mul_zero] at hv; omega
    · exact e
    · rw [e] at hv; omega
  rw [v1,Nat.mul_one] at hv
  change Prime c ∧ c ∣ n
  rw [hv]
  exact ⟨hp,hpn⟩

/-- Exact reduction of all noncoprime cases with D no larger than
the two-part, without any prime-count hypothesis. -/
theorem overlap_iff {n d a m : Nat} (hw : Witness n d) (he : n = 2^a*m)
    (ho : ¬ 2 ∣ m) (hD : n/d ≤ 2^a) :
    (¬ n.Coprime (2*(n/d)+1)) ↔
    (n/d=2 ∧ ∃ u t : Nat, n=400*u ∧ d=200*u ∧ IsSigma u t ∧ 961*t=1000*u) := by
  constructor
  · intro hc
    obtain ⟨hp,hpn⟩ := overlap_prime hw he ho hD hc
    rcases short_classification hw he ho hD with ⟨j,hj⟩ | ⟨hm,ed,_⟩
    · have ph : 2*(n/d)+1 = 2^(j+1)+1 := by rw [hj,Nat.pow_succ']
      have hd := (witness_ratio hw).1
      have hh : 2 ≤ j+1 := by
        cases j with
        | zero => rw [hj] at hd; simp at hd
        | succ => omega
      have hq : (2*(n/d)+1-1)*d = 2*n := by
        rw [Nat.add_sub_cancel,Nat.mul_assoc,Nat.mul_comm (n/d),Nat.mul_div_cancel' hw.2.2.1]
      have h := (fermat_near_iff (d := d) hp ph hh (Nat.lt_trans hw.1 hw.2.1) hw.2.2.2).mp
        ⟨hpn,hw.1,hw.2.1,hw.2.2.1,rfl,hq⟩
      exact ⟨by omega,h.2⟩
    · have hpn : 2*(n/d)+1 ∣ 2^a*m := by rw [← he]; exact hpn
      have hd := (witness_ratio hw).1
      rcases hp.2 _ _ hpn with h | h
      · have := Nat.le_of_dvd (show 0 < 2 by decide) (prime_of_power hp h)
        omega
      · have := hp.eq_of_dvd hm h
        omega
  · rintro ⟨hq,u,t,hu,_⟩
    rw [hq,hu]
    exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 5)
      (Nat.dvd_mul_right_of_dvd (by decide) _) (by decide)

end Near
