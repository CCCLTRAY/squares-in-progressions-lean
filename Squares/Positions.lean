import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

namespace Squares

/-- Generalized pentagonal numbers, indexed from zero. -/
def h (i : ℕ) : ℤ :=
  let b : ℤ := ↑(i / 2)
  if i % 2 = 0 then b * (3*b+1) / 2 else (b+1) * (3*b+2) / 2

@[simp] theorem h_zero : h 0 = 0 := by decide
@[simp] theorem h_one : h 1 = 1 := by decide

private theorem parity (i : ℕ) : (∃ k, i = 2*k) ∨ (∃ k, i = 2*k+1) := by
  by_cases he : i % 2 = 0
  · exact .inl ⟨i/2, by omega⟩
  · exact .inr ⟨i/2, by omega⟩

theorem h_even (b : ℕ) : 2*h (2*b) = 3*(b:ℤ)^2+b := by
  unfold h
  simp only [show 2*b/2 = b by omega, show (2*b)%2 = 0 by omega, if_true]
  have : (b:ℤ)*(3*b+1) % 2 = 0 := by
    rw [Int.mul_emod]
    rcases (show (b:ℤ)%2 = 0 ∨ (b:ℤ)%2 = 1 by omega) with h|h
    · rw [h]; simp
    · rw [h, show (3*(b:ℤ)+1)%2 = 0 by omega]; simp
  rw [show 3*(b:ℤ)^2+b = b*(3*(b:ℤ)+1) by ring]
  omega

theorem h_odd (b : ℕ) : 2*h (2*b+1) = 3*(b:ℤ)^2+5*b+2 := by
  unfold h
  simp only [show (2*b+1)/2 = b by omega, show (2*b+1)%2 = 1 by omega, if_neg (by decide : ¬(1:ℕ) = 0)]
  have : ((b:ℤ)+1)*(3*b+2) % 2 = 0 := by
    rw [Int.mul_emod]
    rcases (show ((b:ℤ)+1)%2 = 0 ∨ ((b:ℤ)+1)%2 = 1 by omega) with h|h
    · rw [h]; simp
    · rw [h, show (3*(b:ℤ)+2)%2 = 0 by omega]; simp
  rw [show 3*(b:ℤ)^2+5*b+2 = (b+1)*(3*(b:ℤ)+2) by ring]
  omega

theorem increasing : StrictMono h := by
  apply strictMono_nat_of_lt_succ
  intro i
  rcases parity i with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · linarith [h_even b, h_odd b, Int.natCast_nonneg b]
  · rw [show 2*b+1+1 = 2*(b+1) by omega]
    have he := h_even (b+1)
    push_cast at he
    linarith [he, h_odd b, Int.natCast_nonneg b]

theorem square_iff (u : ℤ) : (∃ x : ℤ, 1 + 24*u = x^2) ↔ ∃ i, u = h i := by
  constructor
  · rintro ⟨x, hx⟩
    let y : ℤ := ↑x.natAbs
    have hy : 0 ≤ y := Int.natCast_nonneg _
    have hy2 : y^2 = 1 + 24*u := (Int.natAbs_sq _).trans hx.symm
    have hr : y%6 * (y%6) % 6 = 1 := by
      rw [← Int.mul_emod, ← sq, hy2]; omega
    have hh : y%6 = 1 ∨ y%6 = 5 := by
      rcases (show y%6 = 0 ∨ y%6 = 1 ∨ y%6 = 2 ∨ y%6 = 3 ∨ y%6 = 4 ∨ y%6 = 5 by omega) with h|h|h|h|h|h <;> first | omega | (rw [h] at hr; norm_num at hr)
    let b := (y/6).toNat
    rcases hh with he|he
    · refine ⟨2*b, ?_⟩
      rw [show y = 6*(b:ℤ)+1 by unfold b; omega] at hy2
      linarith [h_even b]
    · refine ⟨2*b+1, ?_⟩
      rw [show y = 6*(b:ℤ)+5 by unfold b; omega] at hy2
      linarith [h_odd b]
  · rintro ⟨i, rfl⟩
    rcases parity i with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact ⟨6*b+1, by linarith [h_even b]⟩
    · exact ⟨6*b+5, by linarith [h_odd b]⟩

/-- Starting at the third hit or later costs at least a whole jump. -/
theorem span {i k : ℕ} (hi : 2 ≤ i) (hk : 2 ≤ k) :
    h i + h (k+1) ≤ h (i+k) := by
  rcases parity i with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases parity k with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
    have ha : (1:ℤ) ≤ a := by omega
  all_goals
    have hb : (1:ℤ) ≤ b := by omega
    have hab : (b:ℤ) ≤ a*b := by nlinarith
  · rw [show 2*a+2*b = 2*(a+b) by omega]
    have e := h_even (a+b)
    push_cast at e
    linarith [h_even a, h_odd b]
  · rw [show 2*a+(2*b+1) = 2*(a+b)+1 by omega, show 2*b+1+1 = 2*(b+1) by omega]
    have e := h_odd (a+b)
    have f := h_even (b+1)
    push_cast at e f
    linarith [h_even a]
  · rw [show 2*a+1+2*b = 2*(a+b)+1 by omega]
    have e := h_odd (a+b)
    push_cast at e
    linarith [h_odd a, h_odd b]
  · rw [show 2*a+1+(2*b+1) = 2*(a+b+1) by omega, show 2*b+1+1 = 2*(b+1) by omega]
    have e := h_even (a+b+1)
    have f := h_even (b+1)
    push_cast at e f
    linarith [h_odd a]

theorem square_scale {z u : ℤ} (hz : z ≠ 0) :
    (∃ x : ℤ, z^2 * u = x^2) ↔ ∃ x : ℤ, u = x^2 := by
  constructor
  · rintro ⟨x, hx⟩
    have hd : z^2 ∣ x^2 := ⟨u, hx.symm⟩
    obtain ⟨y, rfl⟩ := (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hd
    rw [mul_pow] at hx
    exact ⟨y, mul_left_cancel₀ (pow_ne_zero 2 hz) hx⟩
  · rintro ⟨x, rfl⟩
    exact ⟨z*x, (mul_pow z x 2).symm⟩

end Squares
