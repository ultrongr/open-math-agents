import OMAStatements.S_oeis_a226617
import Mathlib

-- Credit: @ultrongr

open Function OMA.S_oeis_a226617

private theorem a226617_witness (n : ℕ) (hn : 0 < n) :
    ∃ r q k : ℕ, 0 < r ∧ 0 < k ∧ Odd k ∧
      k + 1 = 2 ^ n * q ∧ 3 ^ n * q = k + 2 ^ r := by
  have hpow : (2 : ℕ) ^ n < 3 ^ n := Nat.pow_lt_pow_left (by decide) (by omega)
  let d : ℕ := 3 ^ n - 2 ^ n
  have hd : 0 < d := Nat.sub_pos_of_lt hpow
  have hd_sum : d + 2 ^ n = 3 ^ n := Nat.sub_add_cancel hpow.le
  obtain ⟨j, hj⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have hp2 : (2 : ℕ) ^ n % 2 = 0 := by rw [hj, pow_succ]; omega
  have h3 : Odd (3 : ℕ) := by decide
  have hp3 : (3 : ℕ) ^ n % 2 = 1 := Nat.odd_iff.mp (h3.pow)
  have hodd : Odd d := Nat.odd_iff.mpr (by omega)
  let r := d.totient
  have hr : 0 < r := Nat.totient_pos.mpr hd
  have hbig : 1 < (2 : ℕ) ^ r := by
    simpa using (pow_lt_pow_right₀ (by decide : 1 < (2 : ℕ)) hr)
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hbig.le).mp
    (Nat.ModEq.pow_totient hodd.coprime_two_left).symm
  have hq_pos : 0 < q := by
    by_contra h
    have hzero : q = 0 := by omega
    rw [hzero, mul_zero] at hq
    omega
  have htwo : 1 < (2 : ℕ) ^ n * q := by
    have hbase : 1 < (2 : ℕ) ^ n := by
      simpa using (pow_lt_pow_right₀ (by decide : 1 < (2 : ℕ)) hn)
    calc
      1 < (2 : ℕ) ^ n := hbase
      _ = 2 ^ n * 1 := by rw [mul_one]
      _ ≤ 2 ^ n * q := Nat.mul_le_mul_left _ hq_pos
  let k := 2 ^ n * q - 1
  have hk : k + 1 = 2 ^ n * q := by dsimp [k]; omega
  have hk_odd : Odd k := by
    apply Nat.odd_iff.mpr
    have he : 2 ^ n * q % 2 = 0 := by
      rw [Nat.mul_mod, hp2, zero_mul, Nat.zero_mod]
    omega
  refine ⟨r, q, k, hr, by omega, hk_odd, hk, ?_⟩
  have hsum := congrArg (fun t : ℕ => t * q) hd_sum
  rw [add_mul] at hsum
  omega

private theorem a226617_odd_run (n q k : ℕ) (hk : k + 1 = 2 ^ n * q)
    (hkpos : 0 < k) (hkodd : Odd k) :
    ∀ i ≤ n, (T k)^[i] 1 + k = 2 ^ (n - i) * 3 ^ i * q ∧ (0 < i → 1 < (T k)^[i] 1) := by
  intro i
  induction i with
  | zero => simpa [Nat.add_comm] using hk
  | succ i ih =>
    intro hi
    obtain ⟨heq, hgt⟩ := ih (by omega)
    have hs : n - i = (n - (i + 1)) + 1 := by omega
    rw [hs, pow_succ] at heq
    have heq' : (T k)^[i] 1 + k = 2 * (2 ^ (n - (i + 1)) * 3 ^ i * q) := by
      convert heq using 1 <;> ring
    have hxodd := Nat.odd_iff.mp hkodd
    have hxmod : ((T k)^[i] 1) % 2 ≠ 0 := by omega
    have hxpos : 0 < (T k)^[i] 1 := by
      rcases Nat.eq_zero_or_pos i with rfl | h
      · simp
      · have := hgt h
        omega
    rw [Function.iterate_succ_apply', T, if_neg hxmod]
    constructor
    · rw [pow_succ]
      have hscale : 2 ^ (n - (i + 1)) * (3 ^ i * 3) * q =
          3 * (2 ^ (n - (i + 1)) * 3 ^ i * q) := by ring
      rw [hscale]
      omega
    · intro _
      omega

private theorem a226617_even_run (k r : ℕ) :
    ∀ j ≤ r, (T k)^[j] (2 ^ r) = 2 ^ (r - j) := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hs : r - j = (r - (j + 1)) + 1 := by omega
    rw [hs, pow_succ, T]
    simp

theorem OMA.solution : type_of% @OMA.S_oeis_a226617.main := by
  intro n hn
  obtain ⟨r, q, k, hr, hkpos, hkodd, hk, hend⟩ := a226617_witness n hn
  have run := a226617_odd_run n q k hk hkpos hkodd
  have hjoin : (T k)^[n] 1 = 2 ^ r := by
    have he := (run n le_rfl).1
    simp only [Nat.sub_self, pow_zero, one_mul] at he
    omega
  have ht (j : ℕ) (hj : j ≤ r) : (T k)^[n + j] 1 = 2 ^ (r - j) := by
    rw [Nat.add_comm n j, Function.iterate_add_apply, hjoin, a226617_even_run k r j hj]
  have hp : Function.IsPeriodicPt (T k) (n + r) 1 := by
    show (T k)^[n + r] 1 = 1
    rw [ht r le_rfl, Nat.sub_self, pow_zero]
  have hminpos := hp.minimalPeriod_pos (by omega : 0 < n + r)
  have hm : Function.minimalPeriod (T k) 1 = n + r := by
    apply Nat.le_antisymm (hp.minimalPeriod_le (by omega))
    by_contra hall
    let m := Function.minimalPeriod (T k) 1
    have hmpos : 0 < m := hminpos
    have hmlt : m < n + r := by dsimp [m]; omega
    have hfix : (T k)^[m] 1 = 1 := Function.isPeriodicPt_minimalPeriod _ _
    by_cases hmn : m ≤ n
    · have := (run m hmn).2 hmpos
      omega
    · have he : (T k)^[m] 1 = 2 ^ (r - (m - n)) := by
        conv_lhs => rw [show m = n + (m - n) by omega]
        exact ht (m - n) (by omega)
      have hh : 0 < r - (m - n) := by omega
      have hgt : 1 < (2 : ℕ) ^ (r - (m - n)) := by
        simpa using (pow_lt_pow_right₀ (by decide : 1 < (2 : ℕ)) hh)
      omega
  refine ⟨k, hkodd, hminpos, ?_⟩
  rw [hm]
  classical
  have hfilter : ((Finset.range (n + r)).filter (fun i => Odd ((T k)^[i] 1))) =
      Finset.range n := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    have hko := Nat.odd_iff.mp hkodd
    constructor
    · rintro ⟨hib, hio⟩
      by_contra hi
      have he : (T k)^[i] 1 = 2 ^ (r - (i - n)) := by
        conv_lhs => rw [show i = n + (i - n) by omega]
        exact ht (i - n) (by omega)
      have hh : r - (i - n) = (r - (i - n) - 1) + 1 := by omega
      rw [Nat.odd_iff, he, hh, pow_succ] at hio
      omega
    · intro hi
      refine ⟨by omega, Nat.odd_iff.mpr ?_⟩
      have he := (run i (by omega)).1
      have hh : n - i = (n - i - 1) + 1 := by omega
      rw [hh, pow_succ] at he
      have he' : (T k)^[i] 1 + k = 2 * (2 ^ (n - i - 1) * 3 ^ i * q) := by
        convert he using 1 <;> ring
      omega
  rw [hfilter, Finset.card_range]