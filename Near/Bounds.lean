import Near.Gap

namespace Near

theorem val_pos' {l : Factors} (hl : Valid l) : 0 < val l := by
  induction l with
  | nil => simp [val]
  | cons z l ih =>
    have hp := (hl z (by simp)).1.1
    exact Nat.mul_pos (Nat.pow_pos (by omega : 0 < z.1)) (ih fun x hx => hl x (by simp [hx]))

theorem bot_pos {l : Factors} (hl : Valid l) : 0 < bot l := by
  induction l with
  | nil => simp [bot]
  | cons z l ih =>
    have hp := (hl z (by simp)).1.1
    exact Nat.mul_pos (by omega : 0 < z.1 - 1) (ih fun x hx => hl x (by simp [hx]))

theorem val_le_sig (l : Factors) : val l ≤ sig l := by
  induction l with
  | nil => exact Nat.le_refl 1
  | cons z l ih => exact Nat.mul_le_mul (geom_ge z.1 z.2) ih

theorem eq_empty {l : Factors} (hl : Valid l) (eq : sig l ≤ val l) : l = [] := by
  cases l with
  | nil => rfl
  | cons z l =>
    have := Nat.mul_lt_mul_of_lt_of_le (geom_gt z.1 z.2 (hl z (by simp)).2)
      (val_le_sig l) (Nat.lt_of_lt_of_le (val_pos' (l := l) fun x hx => hl x (by simp [hx])) (val_le_sig l))
    exact False.elim ((Nat.not_lt_of_le eq) this)

theorem prod_perm {l t : List Nat} (h : l.Perm t) : l.prod = t.prod := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap x y l => simp [Nat.mul_left_comm]
  | trans _ _ ih ij => exact ih.trans ij

theorem perm_info {l t : Factors} (h : l.Perm t) (g : Good l) :
    Good t ∧ val l = val t ∧ sig l = sig t :=
  ⟨⟨(h.map Prod.fst).nodup_iff.mp g.1, fun z hz => g.2 z (h.mem_iff.mpr hz)⟩,
    prod_perm (h.map _), prod_perm (h.map _)⟩

/-- Denominator and precision parameters for one empty interval. -/
def size (k x : Nat) := x^k * (2*x+1)
def prec (k x : Nat) := (k+1) * size k x + k + 2
def step (k x : Nat) := 2 * prec k x + x + 32
def iter (k x j : Nat) := Nat.fold j (fun _ _ y => step k y) x

theorem iterSucc (k x j : Nat) : iter k x (j+1) = iter k (step k x) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (step k) ih

def cap (k B : Nat) := iter k (B+2) (2*k+1) ^ k

theorem iter_ge (k x j : Nat) : x ≤ iter k x j := by
  induction j generalizing x with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    rw [iterSucc]
    exact Nat.le_trans (by unfold step; omega) (ih (step k x))

def Split (k x a : Nat) := a ≤ x ∨ step k x < a

theorem hole (k x j : Nat) (l : List Nat) (hl : l.length ≤ j) :
    ∃ y, x ≤ y ∧ y ≤ iter k x j ∧ ∀ a ∈ l, Split k y a := by
  induction j generalizing x l with
  | zero =>
    have e : l = [] := by simpa using hl
    exact ⟨x, Nat.le_refl _, Nat.le_refl _, by simp [e]⟩
  | succ j ih =>
    by_cases h : ∀ a ∈ l, Split k x a
    · exact ⟨x, Nat.le_refl _, iter_ge _ _ _, h⟩
    · have ex : ∃ a ∈ l, ¬ Split k x a := by
        apply Classical.byContradiction
        exact fun ne => h fun a ha => Classical.byContradiction fun hn => ne ⟨a, ha, hn⟩
      obtain ⟨a,ha,hs⟩ := ex
      obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp ha
      simp only [List.length_append, List.length_cons] at hl
      obtain ⟨y,hy,ht,ok⟩ := ih (step k x) (u++v) (by simp; omega)
      refine ⟨y, Nat.le_trans (by unfold step; omega) hy, by rw [iterSucc]; exact ht, ?_⟩
      intro b hb
      simp only [List.mem_append, List.mem_cons] at hb
      rcases hb with h | rfl | h
      · exact ok b (List.mem_append_left _ h)
      · unfold Split at hs ⊢
        omega
      · exact ok b (List.mem_append_right _ h)

def Small (x : Nat) (l : Factors) := ∀ z ∈ l, z.1 ^ z.2 ≤ x
def Tall (k x : Nat) (l : Factors) := ∀ z ∈ l, z.1 ≤ x ∧ step k x < z.1 ^ z.2
def Far (k x : Nat) (l : Factors) := ∀ z ∈ l, step k x < z.1

theorem group_factors {k x : Nat} (l : Factors)
    (h : ∀ z ∈ l, Split k x z.1 ∧ Split k x (z.1 ^ z.2)) :
    ∃ f t r, l.Perm (f ++ (t ++ r)) ∧ Small x f ∧ Tall k x t ∧ Far k x r := by
  induction l with
  | nil => exact ⟨[],[],[],.nil, by simp [Small], by simp [Tall], by simp [Far]⟩
  | cons z l ih =>
    obtain ⟨f,t,r,perm,s,a,b⟩ := ih fun w hw => h w (by simp [hw])
    obtain ⟨h1,h2⟩ := h z (by simp)
    rcases h2 with lo | hi
    · exact ⟨z::f,t,r,perm.cons z, by simp [Small,lo]; exact fun _ _ => s _, a,b⟩
    rcases h1 with lo | hi'
    · exact ⟨f,z::t,r,(perm.cons z).trans List.perm_middle.symm,s,by simp [Tall,lo,hi]; exact fun _ _ => a _,b⟩
    · refine ⟨f,t,z::r,?_,s,a,by simp [Far,hi']; exact fun _ _ => b _⟩
      rw [← List.append_assoc] at perm ⊢
      exact (perm.cons z).trans List.perm_middle.symm

theorem bound_product {x : Nat} {l : Factors} (hs : Small x l) : val l ≤ x^l.length := by
  induction l with
  | nil => simp [val]
  | cons z l ih =>
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul (hs z (by simp)) (ih fun w hw => hs w (by simp [hw]))

theorem bound_bot {k x : Nat} {l : Factors} (hs : Tall k x l) : bot l ≤ x^l.length := by
  induction l with
  | nil => simp [bot]
  | cons z l ih =>
    have := (hs z (by simp)).1
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul (by omega : z.1 - 1 ≤ x) (ih fun w hw => hs w (by simp [hw]))

end Near
