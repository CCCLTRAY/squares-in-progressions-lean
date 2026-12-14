import Squares.Reduction
import Squares.Local

namespace Squares

private theorem remove_power {p : ℕ} (hp : Nat.Prime p)
    (n : ℕ) (hn : 0 < n) : ∃ k m : ℕ, n = p^k*m ∧ 0 < m ∧ ¬p ∣ m := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hd : p ∣ n
    · obtain ⟨m, rfl⟩ := hd
      have hm : 0 < m := Nat.pos_of_ne_zero (by intro e; simp [e] at hn)
      obtain ⟨k, b, e, hb, hs⟩ := ih m (by nlinarith [hp.two_le]) hm
      refine ⟨k+1,b,?_,hb,hs⟩
      rw [pow_succ', mul_assoc, ← e]
    · exact ⟨0,n,by simp,hn,hd⟩

/-- Split off the full power of the least prime. -/
private theorem split_step {q : ℕ} {a : ℤ} (hq : 0 < q) (hne : q ≠ 1)
    (hc : q.Coprime a.natAbs) :
    ∃ k m : ℕ, q = q.minFac^(k+1)*m ∧ 0 < m ∧ m < q ∧ m.Coprime a.natAbs ∧
      (m ≠ 1 → q.minFac < m.minFac) ∧
      (q.minFac^(k+1)).Coprime a.natAbs ∧
      (roots q a).card ≤ (roots (q.minFac^(k+1)) a).card * (roots m a).card := by
  have hp := Nat.minFac_prime hne
  obtain ⟨j,m,eq,hm,hu⟩ := remove_power hp q hq
  cases j with
  | zero =>
    rw [pow_zero, one_mul] at eq
    exact False.elim (hu (eq ▸ Nat.minFac_dvd q : q.minFac ∣ m))
  | succ k =>
    have hd : m ∣ q := eq.symm ▸ Nat.dvd_mul_left _ _
    have hlt : m < q := by
      have he : q.minFac ≤ q.minFac^(k+1) := Nat.le_self_pow (by omega) _
      nlinarith [hp.two_le]
    have hu' := hc
    rw [eq] at hu'
    obtain ⟨hl,hr⟩ := Nat.coprime_mul_iff_left.mp hu'
    refine ⟨k,m,eq,hm,hlt,hr,?_,hl,?_⟩
    · intro h
      have hle := Nat.minFac_le_of_dvd (Nat.minFac_prime h).two_le ((Nat.minFac_dvd m).trans hd)
      exact lt_of_le_of_ne hle (by intro he; exact hu (he.symm ▸ Nat.minFac_dvd m))
    · conv_lhs => rw [eq]
      exact crt_bound _ (pow_pos hp.pos _) hm ((hp.coprime_iff_not_dvd.mpr hu).pow_left _)

private theorem root_one (a : ℤ) : (roots 1 a).card ≤ 1 :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans (Finset.card_range _).le

/-- Each prime contributes at most four roots. Only primes below 4^e
can cost more than their contribution to the modulus after taking e-th powers. -/
private theorem growth (e D : ℕ) (hd : D = 4^e) (q : ℕ) (a : ℤ) (hq : 0 < q)
    (hc : q.Coprime a.natAbs) (i : ℕ) (hi : q ≠ 1 → i ≤ q.minFac) :
    (roots q a).card^e ≤ D^(D-i)*q := by
  have hd0 : 0 < D := hd.symm ▸ pow_pos (by decide : 0 < 4) e
  induction q using Nat.strong_induction_on generalizing i with
  | h q ih =>
    by_cases he : q = 1
    · subst q
      have h1 := Nat.pow_le_pow_left (root_one a) e
      rw [one_pow] at h1
      exact h1.trans (by rw [mul_one]; exact pow_pos hd0 _)
    obtain ⟨k,m,eq,hm,hlt,hm',hmin,hc',hu⟩ := split_step hq he hc
    have hp := Nat.minFac_prime he
    have he' : (roots (q.minFac^(k+1)) a).card ≤ 4 := by
      rcases eq_or_lt_of_le hp.two_le with h2|h2
      · rw [← h2] at hc' ⊢
        exact binary_roots hc'
      · exact (odd_prime_roots hp h2 hc').trans (by decide)
    have ht := ih m hlt hm hm' (q.minFac+1) hmin
    have hr := Nat.pow_le_pow_left (hu.trans (Nat.mul_le_mul_right _ he')) e
    rw [mul_pow, ← hd] at hr
    have hb : D*D^(D-(q.minFac+1)) ≤ D^(D-i)*q.minFac^(k+1) := by
      have hle := hi he
      have hp' : q.minFac ≤ q.minFac^(k+1) := Nat.le_self_pow (by omega) _
      by_cases hb : D ≤ q.minFac
      · rw [mul_comm]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right hd0 (by omega)) (hb.trans hp')
      · rw [← pow_succ']
        exact le_trans (Nat.pow_le_pow_right hd0 (show D-(q.minFac+1)+1 ≤ D-i by omega))
          (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _))
    apply hr.trans
    apply (Nat.mul_le_mul_left D ht).trans
    rw [← mul_assoc]
    calc
      _ ≤ D^(D-i)*q.minFac^(k+1)*m := Nat.mul_le_mul_right _ hb
      _ = D^(D-i)*q := by rw [mul_assoc, ← eq]

private theorem large_primes (q : ℕ) (a : ℤ) (hq : 0 < q) (hc : q.Coprime a.natAbs)
    (he : q ≠ 1) (hp : 3 < q.minFac) : 5*(roots q a).card^2 ≤ 4*q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    obtain ⟨k,m,eq,hm,hlt,hm',hmin,hc',hu⟩ := split_step hq he hc
    have hp' := Nat.minFac_prime he
    have h5 : 5 ≤ q.minFac := by
      by_contra! h
      have h4 : q.minFac = 4 := by omega
      rw [h4] at hp'
      exact (by decide : ¬Nat.Prime 4) hp'
    have hr : (roots m a).card^2 ≤ m := by
      by_cases h1 : m = 1
      · subst m
        simpa using Nat.pow_le_pow_left (root_one a) 2
      · have := ih m hlt hm hm' h1 (hp.trans (hmin h1))
        omega
    have hbound := Nat.pow_le_pow_left
      (hu.trans (Nat.mul_le_mul_right _ (odd_prime_roots hp' (by omega) hc'))) 2
    rw [mul_pow] at hbound
    have hq' := Nat.mul_le_mul_right m (h5.trans (Nat.le_self_pow (by omega : k+1 ≠ 0) _))
    rw [← eq] at hq'
    omega

private theorem odd_bound (q : ℕ) (a : ℤ) (hq : 0 < q) (hc : q.Coprime a.natAbs)
    (ho : q ≠ 1 → 2 < q.minFac) :
    15*(roots q a).card^2 ≤ 16*q ∨ (q = 3 ∧ (roots q a).card ≤ 2) := by
  by_cases he : q = 1
  · subst q
    have := Nat.pow_le_pow_left (root_one a) 2
    omega
  rcases eq_or_lt_of_le (show 3 ≤ q.minFac from ho he) with h3|h3
  · obtain ⟨k,m,eq,hm,_,hm',hmin,hc',hu⟩ := split_step hq he hc
    have hr := odd_prime_roots (Nat.minFac_prime he) (ho he) hc'
    have hbound := hu.trans (Nat.mul_le_mul_right _ hr)
    have hs := Nat.pow_le_pow_left hbound 2
    rw [mul_pow] at hs
    have hq' := Nat.mul_le_mul_right m
      (le_trans h3.le (Nat.le_self_pow (by omega : k+1 ≠ 0) _))
    rw [← eq] at hq'
    by_cases h1 : m = 1
    · subst m
      have h1 := root_one a
      have h2 := Nat.pow_le_pow_left h1 2
      omega
    · have := large_primes m a hm hm' h1 (by have := hmin h1; omega)
      omega
  · have := large_primes q a hq hc he h3
    omega

private theorem binary_bound {k : ℕ} {a : ℤ} (hc : (2^(k+1)).Coprime a.natAbs) :
    (roots (2^(k+1)) a).card^2 ≤ 2^(k+1) ∨
      (2^(k+1) = 8 ∧ (roots (2^(k+1)) a).card^2 ≤ 16) := by
  have he := Nat.pow_le_pow_left (binary_roots hc) 2
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ 3≤k by omega) with h|h|h|h
  · subst k
    have := Nat.pow_le_pow_left (small_binary hc (.inl rfl)) 2
    omega
  · subst k
    have := Nat.pow_le_pow_left (small_binary hc (.inr rfl)) 2
    omega
  · subst k
    exact .inr ⟨rfl, he⟩
  · exact .inl (he.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ k+1)))

theorem coefficient_bound {q : ℕ} {a : ℤ} (hq : 0 < q) (hc : q.Coprime a.natAbs) :
    4*(roots q a).card^2 ≤ 9*q ∨ (q = 24 ∧ ∃ r : ℤ, a = 1+24*r) := by
  by_cases ht : q ≠ 1 → 2 < q.minFac
  · rcases odd_bound q a hq hc ht with h|⟨h,h'⟩
    · omega
    · have := Nat.pow_le_pow_left h' 2
      omega
  push Not at ht
  obtain ⟨he,h⟩ := ht
  have h2 := le_antisymm h (Nat.minFac_prime he).two_le
  obtain ⟨k,m,eq,hm,_,hm',hmin,hc',hu⟩ := split_step hq he hc
  rw [h2] at eq hc' hu hmin
  have hs := Nat.pow_le_pow_left hu 2
  rw [mul_pow] at hs
  rcases binary_bound hc' with hb|⟨hb,hb'⟩
  · have hm4 : 3*(roots m a).card^2 ≤ 4*m := by
      rcases odd_bound m a hm hm' hmin with e | ⟨e, e'⟩
      · omega
      · have := Nat.pow_le_pow_left e' 2
        omega
    have hh := Nat.mul_le_mul hb hm4
    rw [← mul_left_comm, mul_left_comm (2^(k+1)) 4, ← eq] at hh
    omega
  · have hh := hs.trans (Nat.mul_le_mul_right _ hb')
    rw [hb] at eq
    rcases odd_bound m a hm hm' hmin with hodd | ⟨hm3, _⟩
    · omega
    · by_cases h0 : (roots q a).card = 0
      · left; rw [h0]; simp
      right
      have hq24 : q = 24 := by omega
      rw [hq24] at hc h0 ⊢
      exact ⟨rfl, at24 hc (Nat.pos_of_ne_zero h0)⟩


theorem local_estimates (d : ℕ) : RootBounds d := by
  let D : ℕ := 4^(4*d)
  refine ⟨D^D, ?_⟩
  intro q a hq hc
  have hr := growth (4*d) D rfl q a hq hc 0 (fun _ => Nat.zero_le _)
  rw [Nat.sub_zero] at hr
  exact ⟨hr,coefficient_bound hq hc⟩

/-- Any fixed polynomial range of steps. The threshold may depend on the degree. -/
theorem polynomial_steps (e : ℕ) : ExactOn (fun N q => q ≤ N^e) := by
  apply exact_of_estimates 1 0 (by omega : 2*(e+1) ≠ 0) (local_estimates _)
  intro N q hn hq
  right
  rw [one_mul, pow_mul]
  exact hq.trans ((Nat.pow_le_pow_right (by omega : 0 < N) (Nat.le_succ e)).trans
    (Nat.pow_le_pow_left (count_dominates_length hn) (e+1)))

/-- The hypothesis to be obtained from Section 2 of the paper. -/
def HeightBound : Prop := ∃ C L : ℕ, Height 107 C L

theorem exact_of_height (hh : HeightBound) : ExactOn (fun _ _ => True) := by
  obtain ⟨C,L,h⟩ := hh
  exact exact_of_estimates C L (by decide : 107 ≠ 0) (local_estimates _) (fun _ _ _ _ => .inl h)

theorem bgp_of_height (hh : HeightBound) : BGP := by
  obtain ⟨N₀, hN⟩ := exact_of_height hh
  refine ⟨N₀, ?_⟩
  intro N hn q a hq
  obtain ⟨k, -, -, -, e, hq'⟩ := hN N hn
  rw [e]
  exact (hq' q a hq trivial).1

end Squares
