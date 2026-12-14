import Squares.Windows

namespace Squares

open Finset
open scoped Classical

/-- Residue classes of square roots of a. -/
def roots (q : ℕ) (a : ℤ) : Finset ℕ :=
  (range q).filter fun x => (x:ℤ)^2 % q = a % q

theorem count_le_length (N : ℕ) (q a : ℤ) : Q N q a ≤ N := by
  unfold Q hits
  exact (card_le_card (filter_subset _ _)).trans (card_range N).le

private theorem encode {x y m q : ℕ} (hx : m ≤ x) (hy : m ≤ y)
    (h1 : x%q = y%q) (h2 : (x-m)/q = (y-m)/q) : x = y := by
  have h : (x-m)%q = (y-m)%q := by
    apply Int.ofNat_inj.mp
    rw [Int.natCast_emod, Int.natCast_emod, Int.ofNat_sub hx, Int.ofNat_sub hy,
        Int.emod_eq_emod_iff_emod_sub_eq_zero,
        show (x:ℤ)-m-((y:ℤ)-m) = x-y by ring, ← Int.emod_eq_emod_iff_emod_sub_eq_zero,
        ← Int.natCast_emod, ← Int.natCast_emod, h1]
  have e := Nat.mod_add_div (x-m) q
  rw [h, h2, Nat.mod_add_div] at e
  omega

theorem residue_bound {N q : ℕ} (hq : 0 < q) (a : ℤ) :
    ∃ t : ℕ, q*t^2 ≤ N ∧ Q N q a ≤ (roots q a).card * (t+1) := by
  by_cases he : Q N q a = 0
  · exact ⟨0, by simp, by simp [he]⟩
  have hn : 0 < N := by have := count_le_length N q a; omega
  have ex : ∃ t : ℕ, N ≤ q*(t+1)^2 := by
    refine ⟨N, le_trans ?_ (Nat.le_mul_of_pos_left _ hq)⟩
    nlinarith
  let t := Nat.find ex
  have upper : N ≤ q*(t+1)^2 := Nat.find_spec ex
  refine ⟨t, ?_, ?_⟩
  · by_cases ht : t = 0
    · simp [ht]
    have ht' : ¬N ≤ q*(t-1+1)^2 := Nat.find_min ex (show t-1 < t by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at ht'
    omega
  let f (n : ℕ) := if h : ∃ x : ℤ, a+q*(n:ℤ) = x^2 then h.choose.natAbs else 0
  have spec {n} (hn : n ∈ hits N q a) : (f n : ℤ)^2 = a + q*(n:ℤ) := by
    have e := (mem_hits.mp hn).2
    unfold f
    rw [dif_pos e, Int.natAbs_sq]
    exact e.choose_spec.symm
  have em : ∃ m : ℕ, ∃ n ∈ hits N q a, f n = m := by
    obtain ⟨n, hn⟩ := card_pos.mp (show (hits N q a).card > 0 from Nat.pos_of_ne_zero he)
    exact ⟨f n, n, hn, rfl⟩
  let m := Nat.find em
  obtain ⟨l, hl, hl'⟩ := Nat.find_spec em
  have hm : (m:ℤ)^2 = a + q*(l:ℤ) := by rw [show m = f l from hl'.symm]; exact spec hl
  have lower {n} (hn : n ∈ hits N q a) : m ≤ f n := Nat.find_min' em ⟨n, hn, rfl⟩
  have hqi : (0:ℤ) < q := by omega
  unfold Q
  rw [← card_range (t+1), ← card_product]
  apply card_le_card_of_injOn (fun n => (f n % q, (f n - m) / q))
  · intro n hn'
    have hs := spec hn'
    apply mem_product.mpr
    constructor
    · apply mem_filter.mpr
      refine ⟨mem_range.mpr (Nat.mod_lt _ hq), ?_⟩
      change ((↑(f n % q)):ℤ)^2 % q = a % q
      rw [Int.natCast_emod, sq, ← Int.mul_emod, ← sq, hs, Int.add_mul_emod_self_left]
    · apply mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul hq).mpr
      change f n - m < (t+1) * q
      have hnn : (n:ℤ) < N := by have := (mem_hits.mp hn').1; omega
      have hsq : ((f n:ℤ)-m)^2 < (q:ℤ)*N := by
        have hmn : (m:ℤ) ≤ f n := by exact_mod_cast lower hn'
        nlinarith [mul_nonneg (Int.natCast_nonneg m) (sub_nonneg.mpr hmn),
          mul_lt_mul_of_pos_left hnn hqi, mul_nonneg hqi.le (Int.natCast_nonneg l)]
      have up : (N:ℤ) ≤ q*((t:ℤ)+1)^2 := by exact_mod_cast upper
      have b : (f n:ℤ)-m < ((t:ℤ)+1)*q := by
        by_contra! h
        nlinarith [mul_le_mul_of_nonneg_left up hqi.le,
          pow_le_pow_left₀ (by positivity : (0:ℤ) ≤ ((t:ℤ)+1)*q) h 2]
      apply Int.ofNat_lt.mp
      rw [Int.ofNat_sub (lower hn')]
      push_cast
      exact b
  · intro n hn' j hj hij
    have hf : f n = f j := encode (lower hn') (lower hj) (congrArg Prod.fst hij) (congrArg Prod.snd hij)
    have e := spec hn'
    rw [hf, spec hj] at e
    exact Int.ofNat_inj.mp (mul_left_cancel₀ hqi.ne' (add_left_cancel e.symm))

end Squares
