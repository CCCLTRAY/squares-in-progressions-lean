import Squares.Windows

namespace Squares

open Finset

/-- A common prime gives either a square scaling or a shorter progression
containing at least as many hits. In both cases the step decreases. -/
theorem descent {N q : ℕ} {a : ℤ} (hq : 0 < q) (hu : ¬q.Coprime a.natAbs)
    (hn : 0 < Q N q a) :
    (∃ (p b : ℕ) (c : ℤ), 0 < p ∧ 0 < b ∧ b < q ∧ q = p^2*b ∧ a = (p:ℤ)^2*c) ∨
    (∃ (b : ℕ) (c : ℤ), 0 < b ∧ b < q ∧ Q N q a ≤ Q (N/2+1) b c) := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (mt Nat.coprime_iff_gcd_eq_one.mpr hu)
  have hdq := hd.trans (Nat.gcd_dvd_left q a.natAbs)
  have hda : (p:ℤ) ∣ a := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr
    (hd.trans (Nat.gcd_dvd_right q a.natAbs)))
  have h2 := hp.two_le
  have hp0 : (p:ℤ) ≠ 0 := by omega
  obtain ⟨d, hqd⟩ := hdq
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by intro h; simp [h] at hqd; omega)
  have hds : d < q := by nlinarith
  have factor {n} (hn' : n ∈ hits N q a) : ∃ x : ℤ, a+(q:ℤ)*n = p^2*x^2 := by
    obtain ⟨x, hx⟩ := (mem_hits.mp hn').2
    have hd' : (p:ℤ) ∣ x^2 := by
      rw [← hx]
      obtain ⟨b, hb⟩ := hda
      refine ⟨b+(d:ℤ)*n, ?_⟩
      rw [hb, hqd, Nat.cast_mul]; ring
    have hn' := Int.natAbs_dvd_natAbs.mpr hd'
    rw [Int.natAbs_natCast, Int.natAbs_pow] at hn'
    have hx' : (p:ℤ) ∣ x :=
      Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (hp.dvd_of_dvd_pow hn'))
    obtain ⟨y, rfl⟩ := hx'
    exact ⟨y, hx.trans (mul_pow _ _ _)⟩
  have ne : ∃ n, n ∈ hits N q a := card_pos.mp hn
  let l := Nat.find ne
  have hl : l ∈ hits N q a := Nat.find_spec ne
  obtain ⟨x, hx⟩ := factor hl
  by_cases hs : p ∣ d
  · obtain ⟨b, hb⟩ := hs
    have hb0 : 0 < b := Nat.pos_of_ne_zero (by intro h; simp [h] at hb; omega)
    have hq' : q = p^2*b := by rw [hqd, hb]; ring
    refine .inl ⟨p, b, x^2-(b:ℤ)*l, by omega, hb0, by nlinarith, hq', ?_⟩
    rw [hq'] at hx
    push_cast at hx
    linarith
  right
  refine ⟨d, x^2, hd0, hds, ?_⟩
  have congruence {n} (hn' : n ∈ hits N q a) : n = l+p*((n-l)/p) := by
    have hln : l ≤ n := Nat.find_min' ne hn'
    obtain ⟨y, hy⟩ := factor hn'
    have he : (p:ℤ)*((d:ℤ)*↑(n-l)) = p*((p:ℤ)*(y^2-x^2)) := by
      rw [Int.ofNat_sub hln]
      rw [hqd] at hx hy
      push_cast at hx hy
      linarith
    have hdv : p ∣ d*(n-l) := by
      apply Int.natCast_dvd_natCast.mp
      rw [Nat.cast_mul]
      exact ⟨y^2-x^2, mul_left_cancel₀ hp0 he⟩
    have hpn := (hp.dvd_mul.mp hdv).resolve_left hs
    rw [Nat.mul_div_cancel' hpn]; omega
  unfold Q
  apply card_le_card_of_injOn (fun n => (n-l)/p)
  · intro n hn'
    have hc := congruence hn'
    obtain ⟨y, hy⟩ := factor hn'
    apply mem_hits.mpr
    change (n-l)/p < N/2+1 ∧ _
    refine ⟨?_, y, ?_⟩
    · have := (mem_hits.mp hn').1
      have := Nat.mul_le_mul_right ((n-l)/p) h2
      omega
    · have he : (n:ℤ) = l+(p:ℤ)*↑((n-l)/p) := by exact_mod_cast hc
      rw [he, hqd] at hy
      rw [hqd] at hx
      simp only [Nat.cast_mul] at hx hy
      apply mul_left_cancel₀ (pow_ne_zero 2 hp0)
      change (p:ℤ)^2 * (x^2 + d*↑((n-l)/p)) = _
      linarith
  · intro n hn' j hj he
    change (n-l)/p = (j-l)/p at he
    have hh := congruence hn'
    rw [he] at hh
    exact hh.trans (congruence hj).symm

end Squares
