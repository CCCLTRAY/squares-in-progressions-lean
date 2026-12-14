import Squares.Positions

namespace Squares

open Finset
open scoped Classical

/-- All square positions, including zero, in the indicated finite progression. -/
noncomputable def hits (N : ℕ) (q a : ℤ) : Finset ℕ :=
  (range N).filter (fun n => ∃ x : ℤ, a+q*(n:ℤ) = x^2)

noncomputable def Q (N : ℕ) (q a : ℤ) := (hits N q a).card

theorem mem_hits {N n : ℕ} {q a : ℤ} :
    n ∈ hits N q a ↔ n < N ∧ ∃ x : ℤ, a+q*(n:ℤ) = x^2 := by
  simp only [hits, mem_filter, mem_range]

theorem scale (N : ℕ) (q a : ℤ) {z : ℤ} (hz : z ≠ 0) :
    Q N (z^2*q) (z^2*a) = Q N q a := by
  unfold Q
  congr 1
  ext n
  rw [mem_hits, mem_hits, mul_assoc (z^2), ← mul_add, square_scale hz]

theorem mem_window {N n : ℕ} {r : ℤ} :
    n ∈ hits N 24 (1+24*r) ↔ n < N ∧ ∃ j, r+(n:ℤ) = h j := by
  rw [mem_hits, show 1+24*r+24*(n:ℤ) = 1+24*(r+n) by ring, square_iff]

theorem index_bound (k : ℕ) : (k:ℤ) ≤ h k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht : h k < h (k+1) := increasing (by omega)
    change ((k+1:ℕ):ℤ) ≤ h (k+1)
    omega

/-- The window contains at least k+1 squares exactly when it contains
a block of k+1 consecutive generalized pentagonal numbers. -/
theorem block {N k : ℕ} {r : ℤ} :
    k+1 ≤ Q N 24 (1+24*r) ↔ ∃ i, r ≤ h i ∧ h (i+k) < r+N := by
  constructor
  · intro hc
    have ex : ∃ i, r ≤ h i := ⟨r.toNat, by have := index_bound r.toNat; omega⟩
    let i := Nat.find ex
    refine ⟨i, Nat.find_spec ex, ?_⟩
    by_contra! hi
    let f (n : ℕ) := (if H : ∃ j, r+(n:ℤ) = h j then H.choose else 0)
    have spec {n} (hn : n ∈ hits N 24 (1+24*r)) :
        r+(n:ℤ) = h (f n) ∧ i ≤ f n := by
      have he := (mem_window.mp hn).2
      have hf : r+(n:ℤ) = h (f n) := by
        unfold f
        rw [dif_pos he]
        exact he.choose_spec
      exact ⟨hf, Nat.find_min' ex (by omega)⟩
    have ub : Q N 24 (1+24*r) ≤ k := by
      unfold Q
      conv_rhs => rw [← card_range k]
      apply card_le_card_of_injOn (fun n => f n - i)
      · intro n hn
        have hs := (spec hn).1
        have hn' := (mem_window.mp hn).1
        have hj : f n < i+k := increasing.lt_iff_lt.mp (by omega)
        apply mem_range.mpr
        change f n - i < k
        have := (spec hn).2
        omega
      · intro n hn m hm he
        obtain ⟨en, in'⟩ := spec hn
        obtain ⟨em, im⟩ := spec hm
        change f n - i = f m - i at he
        rw [show f n = f m by omega] at en
        omega
    omega
  · rintro ⟨i, hi, hk⟩
    have bd {j : ℕ} (hj : j ∈ range (k+1)) : r ≤ h (i+j) ∧ h (i+j) < r+N := by
      have := mem_range.mp hj
      exact ⟨hi.trans (increasing.monotone (by omega)),
        lt_of_le_of_lt (increasing.monotone (by omega : i+j ≤ i+k)) hk⟩
    unfold Q
    conv_lhs => rw [← card_range (k+1)]
    apply card_le_card_of_injOn (fun j => (h (i+j) - r).toNat)
    · intro j hj
      obtain ⟨l, u⟩ := bd hj
      change (h (i+j) - r).toNat ∈ hits N 24 (1+24*r)
      exact mem_window.mpr ⟨by omega, i+j, by omega⟩
    · intro j hj m hm he
      have l := (bd hj).1
      have l' := (bd hm).1
      change (h (i+j) - r).toNat = (h (i+m) - r).toNat at he
      have hji : i+j = i+m := increasing.injective (by omega)
      omega

/-- For a length between jumps, these and only these shifts tie. -/
def Tie (N k : ℕ) (r : ℤ) : Prop :=
  (h k - N + 1 ≤ r ∧ r ≤ 0) ∨ (r = 1 ∧ (N:ℤ) = h (k+1))

theorem fit {N k : ℕ} (hk : 2 ≤ k) (hu : (N:ℤ) ≤ h (k+1)) (r : ℤ) :
    k+1 ≤ Q N 24 (1+24*r) ↔ Tie N k r := by
  rw [block]
  unfold Tie
  constructor
  · rintro ⟨i, hi, hu'⟩
    rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl|rfl|hl
    · rw [h_zero] at hi
      rw [zero_add] at hu'
      omega
    · rw [h_one] at hi
      rw [Nat.add_comm 1] at hu'
      omega
    · have := span hl hk
      omega
  · rintro (⟨lo, up⟩|⟨rfl, e⟩)
    · exact ⟨0, by simpa, by rw [zero_add]; omega⟩
    · exact ⟨1, by simp, by rw [Nat.add_comm 1]; omega⟩

theorem windows {N k : ℕ} (hk : 2 ≤ k) (lo : h k < N) (hi : (N:ℤ) ≤ h (k+1))
    (r : ℤ) : Q N 24 (1+24*r) ≤ k+1 ∧ (Q N 24 (1+24*r) = k+1 ↔ Tie N k r) ∧
      Q N 24 1 = k+1 := by
  have hu (u : ℤ) : Q N 24 (1+24*u) ≤ k+1 := by
    have hh : h (k+1) < h (k+1+1) := increasing (by omega)
    have hf := fit (N := N) (k := k+1) (by omega) (hi.trans hh.le) u
    unfold Tie at hf
    omega
  have he : k+1 ≤ Q N 24 (1+24*0) := (fit hk hi 0).mpr (.inl ⟨by omega, by omega⟩)
  have hb := hu 0
  norm_num at he hb
  have ht := fit hk hi r
  have hr := hu r
  exact ⟨hr, ⟨fun h => ht.mp h.ge, fun h => le_antisymm hr (ht.mpr h)⟩, by omega⟩

theorem bracket {N : ℕ} (hn : 3 ≤ N) :
    ∃ k : ℕ, 2 ≤ k ∧ h k < N ∧ (N:ℤ) ≤ h (k+1) := by
  have ex : ∃ j : ℕ, (N:ℤ) ≤ h (j+1) :=
    ⟨N, by have := index_bound (N+1); omega⟩
  let k := Nat.find ex
  have he : (N:ℤ) ≤ h (k+1) := Nat.find_spec ex
  have hk : 2 ≤ k := by
    by_contra! ht
    have hh : h (k+1) ≤ h 2 := increasing.monotone (by omega)
    have : h 2 = 2 := by decide
    omega
  refine ⟨k, hk, ?_, he⟩
  have he' : ¬(N:ℤ) ≤ h (k-1+1) := Nat.find_min ex (show k-1 < k by omega)
  rw [show k-1+1 = k by omega] at he'
  omega

end Squares
