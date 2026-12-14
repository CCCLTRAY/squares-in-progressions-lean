import Squares.RootBounds

namespace Squares

/-- Integer form of the final height calculation. The bounds on the maximum
coordinate B and the radical R have been cleared of denominators. -/
theorem height_calculation {N H B R C : ℕ} (hh : 0 < H)
    (lower : H^3 ≤ 8*N^13*B) (support : R^2 ≤ N^25*H^5) (abc : B^10 ≤ C*R^11) :
    H ≤ 8^20*C^2*N^107 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
  apply le_of_mul_le_mul_right _ (pow_pos hh 55)
  calc
    H^5 * H^55 = (H^3)^20 := by ring
    _ ≤ (8*N^13*B)^20 := Nat.pow_le_pow_left lower _
    _ = (8*N^13)^20*(B^10)^2 := by rw [mul_pow, ← pow_mul]
    _ ≤ (8*N^13)^20*(C*R^11)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left abc _)
    _ = (8*N^13)^20*(C^2*(R^2)^11) := by rw [mul_pow C, ← pow_mul, ← pow_mul]
    _ ≤ (8*N^13)^20*(C^2*(N^25*H^5)^11) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left support _))
    _ = (8^20*C^2)*(N^107)^5*H^55 := by ring
    _ ≤ (8^20*C^2)^5*(N^107)^5*H^55 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _))
    _ = (8^20*C^2*N^107)^5*H^55 := by rw [mul_pow (8^20*C^2)]

def vandermonde (x y z w : ℤ) := (x-y)*(x-z)*(x-w)*(y-z)*(y-w)*(z-w)

set_option maxHeartbeats 4000000 in
/-- The five interpolation weights, after clearing the common denominator.
The alternating signs come from deleting one node from the Vandermonde. -/
theorem interpolation (a q i j k l m : ℤ) :
    vandermonde j k l m * (a+q*i)^3 - vandermonde i k l m * (a+q*j)^3 +
    vandermonde i j l m * (a+q*k)^3 - vandermonde i j k m * (a+q*l)^3 +
    vandermonde i j k l * (a+q*m)^3 = 0 := by
  unfold vandermonde
  ring

/-- The simultaneous estimates needed for one choice of five nodes.
In the paper H is the height, B the largest absolute primitive coordinate
and R the radical. The existence of these data is an external input here. -/
def FiveNodeBounds : Prop :=
  ∃ C L : ℕ, ∀ (N q : ℕ) (a : ℤ), 0 < q → q.Coprime a.natAbs → L < Q N q a →
    ∃ B R : ℕ, (max a.natAbs q)^3 ≤ 8*N^13*B ∧
      R^2 ≤ N^25*(max a.natAbs q)^5 ∧ B^10 ≤ C*R^11

theorem height_of_five_nodes (hb : FiveNodeBounds) : HeightBound := by
  obtain ⟨C,L,hs⟩ := hb
  refine ⟨8^20*C^2, L, ?_⟩
  intro N q a hq hc hm
  obtain ⟨B,R,lo,hi,abc⟩ := hs N q a hq hc hm
  have h : q ≤ max a.natAbs q := le_max_right _ _
  exact h.trans (height_calculation (hq.trans_le h) lo hi abc)

theorem exact_of_five_nodes (hb : FiveNodeBounds) : ExactOn (fun _ _ => True) :=
  exact_of_height (height_of_five_nodes hb)

end Squares
