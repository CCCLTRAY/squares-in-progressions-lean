import Squares.Counting

namespace Squares
open Finset

theorem root_mem {q x : ℕ} {a : ℤ} :
    x ∈ roots q a ↔ x < q ∧ (q:ℤ) ∣ (x:ℤ)^2-a := by
  simp only [roots, mem_filter, mem_range, Int.emod_eq_emod_iff_emod_sub_eq_zero,
    Int.dvd_iff_emod_eq_zero]

private theorem project_root {q x m : ℕ} {a : ℤ} (hm : 0 < m) (hd : m ∣ q)
    (hx : x ∈ roots q a) : x % m ∈ roots m a := by
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (Nat.mod_lt _ hm), ?_⟩
  rw [Int.natCast_emod, sq, ← Int.mul_emod, ← sq, Int.emod_eq_emod_iff_emod_sub_eq_zero,
    ← Int.dvd_iff_emod_eq_zero]
  exact (Int.natCast_dvd_natCast.mpr hd).trans (root_mem.mp hx).2

private theorem diff {x y q : ℕ} (h : x%q = y%q) : q ∣ ((x:ℤ)-y).natAbs := by
  rw [← Int.natCast_dvd, Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero,
    ← Int.natCast_emod, ← Int.natCast_emod, h]

theorem crt_bound {l m : ℕ} (a : ℤ) (hl : 0 < l) (hm : 0 < m) (hc : l.Coprime m) :
    (roots (l*m) a).card ≤ (roots l a).card * (roots m a).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun x => (x % l, x % m))
  · intro x hx
    exact mem_product.mpr ⟨project_root hl (Nat.dvd_mul_right _ _) hx,
      project_root hm (Nat.dvd_mul_left _ _) hx⟩
  · intro x hx y hy h
    have h1 : x % l = y % l := congrArg Prod.fst h
    have h2 : x % m = y % m := congrArg Prod.snd h
    have hh := hc.mul_dvd_of_dvd_of_dvd (diff h1) (diff h2)
    rw [← Int.natCast_dvd, Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero,
      ← Int.natCast_emod, ← Int.natCast_emod, Nat.mod_eq_of_lt (root_mem.mp hx).1,
      Nat.mod_eq_of_lt (root_mem.mp hy).1] at hh
    exact Int.ofNat_inj.mp hh

theorem unit_root {q p x : ℕ} {a : ℤ} (hc : q.Coprime a.natAbs) (hp : Nat.Prime p)
    (hd : p ∣ q) (hx : x ∈ roots q a) : ¬p ∣ x := by
  intro he
  have h1 := (Int.natCast_dvd_natCast.mpr hd).trans (root_mem.mp hx).2
  have h2 : (p:ℤ) ∣ (x:ℤ)^2 :=
    by rw [← Nat.cast_pow, Int.natCast_dvd_natCast, sq]; exact he.trans (Nat.dvd_mul_right _ _)
  have hh := Int.dvd_sub h2 h1
  rw [sub_sub_cancel, Int.natCast_dvd] at hh
  exact hp.ne_one ((Nat.Coprime.coprime_dvd_left hd hc).eq_one_of_dvd hh)

private theorem factor_root {q x y : ℕ} {a : ℤ} (hx : x ∈ roots q a) (hy : y ∈ roots q a) :
    (q:ℤ) ∣ ((y:ℤ)-x)*(y+x) := by
  rw [show ((y:ℤ)-x)*(y+x) = (y^2-a)-(x^2-a) by ring]
  exact Int.dvd_sub (root_mem.mp hy).2 (root_mem.mp hx).2

private theorem cancel_unit {p : ℕ} {u v : ℤ} (hp : Nat.Prime p) (e : ℕ)
    (hd : ((p^e:ℕ):ℤ) ∣ u*v) (hn : ¬(p:ℤ) ∣ u) : ((p^e:ℕ):ℤ) ∣ v := by
  rw [Int.natCast_dvd, Int.natAbs_mul] at hd
  rw [Int.natCast_dvd] at hn ⊢
  exact ((hp.coprime_iff_not_dvd.mpr hn).pow_left e).dvd_of_dvd_mul_left hd

private theorem two_signs {x y d : ℕ} (hh : (d:ℤ) ∣ (y:ℤ)-x ∨ (d:ℤ) ∣ (y:ℤ)+x) :
    (y:ℤ) % d ∈ ({(x:ℤ)%d, (-(x:ℤ))%d} : Finset ℤ) := by
  simp only [mem_insert, mem_singleton, Int.emod_eq_emod_iff_emod_sub_eq_zero,
    ← Int.dvd_iff_emod_eq_zero, sub_neg_eq_add]
  exact hh

private theorem two_lifts {q d b x : ℕ} {a : ℤ} (hd : 0 < d) (hb : q = b*d)
    (h : ∀ y ∈ roots q a, (d:ℤ) ∣ (y:ℤ)-x ∨ (d:ℤ) ∣ (y:ℤ)+x) :
    (roots q a).card ≤ 2*b := by
  let S : Finset ℤ := {(x:ℤ)%d, (-(x:ℤ))%d}
  have hs : S.card ≤ 2 := by
    unfold S
    exact (card_insert_le _ _).trans (by simp)
  refine le_trans (b := (S ×ˢ range b).card) ?_ (by rw [card_product, card_range]; exact Nat.mul_le_mul_right b hs)
  apply card_le_card_of_injOn (fun y : ℕ => ((y:ℤ)%d, y/d))
  · intro y hy
    apply mem_product.mpr
    exact ⟨two_signs (h y hy), mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr
      ((root_mem.mp hy).1.trans_eq hb))⟩
  · intro y hy z hz he
    have he' : (y:ℤ)%d = (z:ℤ)%d := congrArg Prod.fst he
    rw [← Int.natCast_emod, ← Int.natCast_emod] at he'
    have h1 := Int.ofNat_inj.mp he'
    have h2 : y/d = z/d := congrArg Prod.snd he
    have e := Nat.mod_add_div y d
    rw [h1, h2, Nat.mod_add_div] at e
    exact e.symm

theorem odd_prime_roots {p k : ℕ} {a : ℤ} (hp : Nat.Prime p) (hp2 : 2 < p)
    (hc : (p^(k+1)).Coprime a.natAbs) : (roots (p^(k+1)) a).card ≤ 2 := by
  by_cases he : (roots (p^(k+1)) a).Nonempty
  · obtain ⟨x,hx⟩ := he
    have ux := unit_root hc hp (by rw [pow_succ]; exact Nat.dvd_mul_left _ _) hx
    apply two_lifts (x:=x) (b:=1) (d:=p^(k+1)) (pow_pos hp.pos _) (one_mul _).symm
    intro y hy
    have hd := factor_root hx hy
    by_cases hn : (p:ℤ) ∣ (y:ℤ)-x
    · left
      rw [mul_comm] at hd
      apply cancel_unit hp _ hd
      intro hs
      have hu := Int.dvd_sub hs hn
      rw [show (y:ℤ)+x-(y-x) = ↑(2*x:ℕ) by push_cast; ring, Int.natCast_dvd_natCast] at hu
      have := Nat.le_of_dvd (by decide : 0 < 2) ((hp.dvd_mul.mp hu).resolve_right ux)
      omega
    · exact .inr (cancel_unit hp _ hd hn)
  · rw [not_nonempty_iff_eq_empty.mp he]; simp

private theorem halve {k : ℕ} {u v : ℤ}
    (hd : ((2^(k+1):ℕ):ℤ) ∣ u*v) (h : ¬ (4:ℤ) ∣ u) :
    ((2^k:ℕ):ℤ) ∣ v := by
  by_cases h2 : (2:ℤ) ∣ u
  · obtain ⟨b,rfl⟩ := h2
    have hn : ¬(2:ℤ) ∣ b := by omega
    rw [pow_succ', Nat.cast_mul, mul_assoc] at hd
    exact cancel_unit Nat.prime_two k (Int.dvd_of_mul_dvd_mul_left (by decide : ((2:ℕ):ℤ) ≠ 0) hd) hn
  · apply cancel_unit Nat.prime_two k _ h2
    exact (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 (Nat.le_succ k))).trans hd

theorem binary_roots {k : ℕ} {a : ℤ} (hc : (2^(k+1)).Coprime a.natAbs) :
    (roots (2^(k+1)) a).card ≤ 4 := by
  by_cases he : (roots (2^(k+1)) a).Nonempty
  · obtain ⟨x,hx⟩ := he
    have ux := unit_root hc Nat.prime_two (by rw [pow_succ]; exact Nat.dvd_mul_left _ _) hx
    apply two_lifts (x:=x) (b:=2) (d:=2^k) (by positivity) (pow_succ' 2 k)
    intro y hy
    have hd := factor_root hx hy
    by_cases hn : (4:ℤ) ∣ (y:ℤ)-x
    · rw [mul_comm] at hd
      exact .inl (halve hd (by omega))
    · exact .inr (halve hd hn)
  · rw [not_nonempty_iff_eq_empty.mp he]; simp

theorem small_binary {q : ℕ} {a : ℤ} (hc : q.Coprime a.natAbs)
    (hq : q = 2 ∨ q = 4) : (roots q a).card ≤ q/2 := by
  rw [← card_range (q/2)]
  apply card_le_card_of_injOn (fun x => x/2)
  · intro x hx
    have hl := (root_mem.mp hx).1
    apply mem_range.mpr
    change x/2 < q/2
    omega
  · intro x hx y hy he
    have hd : 2 ∣ q := by omega
    have hu := unit_root hc Nat.prime_two hd hx
    have hv := unit_root hc Nat.prime_two hd hy
    change x/2 = y/2 at he
    omega

theorem at24 {a : ℤ} (hc : Nat.Coprime 24 a.natAbs)
    (hr : 0 < (roots 24 a).card) : ∃ r : ℤ, a = 1+24*r := by
  obtain ⟨x,hx⟩ := card_pos.mp hr
  have h2 := unit_root hc Nat.prime_two (by decide) hx
  have h3 := unit_root hc Nat.prime_three (by decide) hx
  have ht : ∀ j : Fin 24, ¬2 ∣ j.val → ¬3 ∣ j.val → (j.val:ℤ)^2%24 = 1 := by decide
  have he := (mem_filter.mp hx).2
  have h1 : (x:ℤ)^2%24 = 1 := ht ⟨x,(root_mem.mp hx).1⟩ h2 h3
  norm_num at he
  exact ⟨a/24, by omega⟩

end Squares
