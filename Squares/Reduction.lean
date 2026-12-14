import Squares.Counting
import Squares.Descent

namespace Squares

/-- The height consequence of the five-node argument, with a constant
allowance for zero and for too few nonzero hits. -/
def Height (d C L : ℕ) : Prop :=
  ∀ (N q : ℕ) (a : ℤ), 0 < q → q.Coprime a.natAbs →
    L < Q N q a → q ≤ C*N^d

/-- Two elementary local estimates on primitive residue classes.
The first uses exponent 1/(4d). The second bounds the coefficient by 3/2
away from step 24 and the unit square class. -/
def RootBounds (d : ℕ) : Prop :=
  ∃ A : ℕ, ∀ (q : ℕ) (a : ℤ), 0 < q → q.Coprime a.natAbs →
    (roots q a).card^(4*d) ≤ A*q ∧
    (4*(roots q a).card^2 ≤ 9*q ∨ (q = 24 ∧ ∃ r : ℤ, a = 1+24*r))

private theorem error_term {A C N q r d : ℕ} (hd : d ≠ 0) (hn : 100^4*(A*C) ≤ N)
    (hr : r^(4*d) ≤ A*q) (hq : q ≤ C*N^d) : (100*r)^2 ≤ N := by
  have ht : r^4 ≤ A*C*N := by
    apply (Nat.pow_le_pow_iff_left hd).mp
    rw [← pow_mul, mul_pow]
    have h : A*C ≤ (A*C)^d := Nat.le_self_pow hd _
    calc
      r^(4*d) ≤ A*q := hr
      _ ≤ A*(C*N^d) := Nat.mul_le_mul_left A hq
      _ = A*C*N^d := by rw [mul_assoc]
      _ ≤ (A*C)^d*N^d := Nat.mul_le_mul_right _ h
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [← pow_mul, mul_pow, show 2*2 = 4 from rfl]
  calc
    100^4*r^4 ≤ 100^4*(A*C*N) := Nat.mul_le_mul_left _ ht
    _ = 100^4*(A*C)*N := by rw [← mul_assoc]
    _ ≤ N^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hn

private theorem leading_term {N q r t : ℕ}
    (ht : q*t^2 ≤ N) (hr : 4*r^2 ≤ 9*q) (he : (100*r)^2 ≤ N) :
    5*(r*(t+1))^2 ≤ 12*N := by
  have hm : 4*(r*t)^2 ≤ 9*N := by
    rw [mul_pow, ← mul_assoc]
    exact (Nat.mul_le_mul_right (t^2) hr).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ ht)
  have hs : (r*t+r)^2*20 ≤ 21*(r*t)^2+420*r^2 := by
    exact_mod_cast (show ((r:ℤ)*t+r)^2*20 ≤ 21*((r:ℤ)*t)^2+420*(r:ℤ)^2 by
      nlinarith [sq_nonneg ((r:ℤ)*t-20*r)])
  rw [mul_add, mul_one]
  rw [mul_pow] at he
  omega

private theorem jump_estimates {k : ℕ} (hk : 100 ≤ k) :
    12*h (k+1) < 5*((k:ℤ)+1)^2 ∧ h (k+1)+2 ≤ 2*h k := by
  rcases (show (∃ b, k = 2*b) ∨ (∃ b, k = 2*b+1) by
    by_cases ht : k%2 = 0
    · exact .inl ⟨k/2, by omega⟩
    · exact .inr ⟨k/2, by omega⟩) with ⟨b,rfl⟩|⟨b,rfl⟩
  · have hb : (50:ℤ) ≤ b := by omega
    push_cast
    constructor <;> nlinarith [h_even b, h_odd b]
  · rw [show 2*b+1+1 = 2*(b+1) by omega]
    have hb : (50:ℤ) ≤ b := by omega
    have he := h_even (b+1)
    push_cast at he ⊢
    constructor <;> nlinarith [he, h_odd b]

private theorem long_window {N : ℕ} (hn : 10000 ≤ N) :
    12*N < 5*(Q N 24 1)^2 ∧ Q (N/2+1) 24 1 < Q N 24 1 := by
  obtain ⟨k, hk, lo, hi⟩ := bracket (N:=N) (by omega)
  have hbig : 100 ≤ k := by
    by_contra! hc
    have he : h (k+1) ≤ h 100 := increasing.monotone (by omega)
    have hf : h 100 = 3775 := by decide
    omega
  obtain ⟨ha, hb⟩ := jump_estimates hbig
  rw [(windows hk lo hi 0).2.2]
  constructor
  · have hh : 12*(N:ℤ) < 5*((k:ℤ)+1)^2 := by omega
    exact_mod_cast hh
  · by_contra! he
    have hl : k+1 ≤ Q (N/2+1) 24 (1+24*0) := by simpa using he
    obtain ⟨i, -, hi'⟩ := block.mp hl
    have := increasing.monotone (show k ≤ i+k by omega)
    omega

def Family (q : ℕ) (a : ℤ) : Prop :=
  ∃ (z : ℕ) (r : ℤ), 0 < z ∧ q = z^2*24 ∧ a = (z:ℤ)^2*(1+24*r)

private theorem reduction {d : ℕ} (C L : ℕ) (hd : d ≠ 0) (hl : RootBounds d) :
    ∃ B : ℕ, ∀ (q N : ℕ) (a : ℤ), 0 < q → B < Q N q a → Q N 24 1 ≤ Q N q a →
      (Height d C L ∨ q ≤ C*(Q N q a)^d) → Q N q a = Q N 24 1 ∧ Family q a := by
  obtain ⟨A,localBound⟩ := hl
  let B := 10000 + L + 100^4*(A*C)
  refine ⟨B, ?_⟩
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro N a hq hb hw guard
    have hn := count_le_length N q a
    have hn' : 10000 ≤ N := by unfold B at hb; omega
    obtain ⟨hlow, hshort⟩ := long_window hn'
    by_cases hpr : q.Coprime a.natAbs
    · obtain ⟨hr, hcase⟩ := localBound q a hq hpr
      rcases hcase with hg | ⟨rfl, r, rfl⟩
      · have hc : q ≤ C*N^d := by
          rcases guard with height | small
          · exact height N q a hq hpr (by unfold B at hb; omega)
          · exact small.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hn d))
        have he := error_term hd (by unfold B at hb; omega : 100^4*(A*C) ≤ N) hr hc
        obtain ⟨t, ht, hq'⟩ := residue_bound (N:=N) hq a
        have hlt := leading_term ht hg he
        have hv := Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left (hw.trans hq') 2)
        omega
      · obtain ⟨k, hk, lo, hi⟩ := bracket (N:=N) (by omega)
        obtain ⟨hu, -, hx⟩ := windows hk lo hi r
        norm_num at hw ⊢
        exact ⟨by omega, 1, r, by decide, by decide, by ring⟩
    · rcases descent hq hpr (by omega : 0 < Q N q a) with
        ⟨p,b,c,hp,hb',hsmall,rfl,rfl⟩ | ⟨b,c,hb',hsmall,hu⟩
      · have eq : Q N ((↑(p^2*b:ℕ)):ℤ) ((p:ℤ)^2*c) = Q N b c := by
          rw [Nat.cast_mul, Nat.cast_pow, scale N _ _ (by omega : (p:ℤ) ≠ 0)]
        rw [eq] at hb hw guard ⊢
        obtain ⟨he, z,r,hz,hb'',hc⟩ := ih b hsmall N c hb' hb hw
          (guard.imp_right (fun h => hsmall.le.trans h))
        refine ⟨he, p*z, r, Nat.mul_pos hp hz, ?_, ?_⟩
        · rw [hb'']; ring
        · rw [hc, Nat.cast_mul]; ring
      · have he := (ih b hsmall (N/2+1) c hb' (hb.trans_le hu)
          (hshort.le.trans (hw.trans hu)) (guard.imp_right (fun h =>
            hsmall.le.trans (h.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hu d)))))).1
        omega

/-- The eventual equality formulation, with the maximizing progression explicit. -/
def BGP : Prop :=
  ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (q : ℕ) (a : ℤ), 0 < q → Q N q a ≤ Q N 24 1

/-- Exact count and all ties for any set of steps satisfying the displayed bound. -/
def ExactOn (P : ℕ → ℕ → Prop) : Prop :=
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ k : ℕ, 2 ≤ k ∧ h k < N ∧ (N:ℤ) ≤ h (k+1) ∧
      Q N 24 1 = k+1 ∧ ∀ (q : ℕ) (a : ℤ), 0 < q → P N q →
      Q N q a ≤ k+1 ∧ (Q N q a = k+1 ↔
        ∃ (z : ℕ) (r : ℤ), 0 < z ∧ q = z^2*24 ∧ a = (z:ℤ)^2*(1+24*r) ∧ Tie N k r)

theorem exact_of_estimates {d : ℕ} (C L : ℕ) (hd : d ≠ 0) (hl : RootBounds d)
    {P : ℕ → ℕ → Prop}
    (hp : ∀ N q, 10000 ≤ N → P N q → Height d C L ∨ q ≤ C*(Q N 24 1)^d) :
    ExactOn P := by
  obtain ⟨B,red⟩ := reduction C L hd hl
  refine ⟨(h B).toNat+10000, ?_⟩
  intro N hn
  obtain ⟨k,hk,lo,hi⟩ := bracket (N:=N) (by omega)
  have e := (windows hk lo hi 0).2.2
  have hb : B < k+1 := by
    have : B < k+1 := increasing.lt_iff_lt.mp (by omega)
    exact this
  refine ⟨k,hk,lo,hi,e,?_⟩
  intro q a hq hP
  have hw (h : k+1 ≤ Q N q a) := red q N a hq (hb.trans_le h) (by omega)
    ((hp N q (by omega) hP).imp_right (fun b =>
      b.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) d))))
  have hs (z : ℕ) (r : ℤ) (hz : 0 < z) :
      Q N (↑(z^2*24:ℕ)) ((z:ℤ)^2*(1+24*r)) = k+1 ↔ Tie N k r := by
    push_cast
    rw [scale N 24 (1+24*r) (by omega : (z:ℤ) ≠ 0)]
    exact (windows hk lo hi r).2.1
  constructor
  · by_contra! h
    have := (hw h.le).1
    omega
  · constructor
    · intro h
      obtain ⟨z,r,hz,rfl,rfl⟩ := (hw h.ge).2
      exact ⟨z,r,hz,rfl,rfl,(hs z r hz).mp h⟩
    · rintro ⟨z,r,hz,rfl,rfl,ht⟩
      exact (hs z r hz).mpr ht


theorem count_dominates_length {N : ℕ} (hn : 10000 ≤ N) : N ≤ (Q N 24 1)^2 := by
  have := (long_window hn).1
  omega

end Squares
