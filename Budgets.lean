import Residual

/-! Exact sampling on the integer grid and least budgets.
Author dIHlHIb. AI-assisted, without human review. -/
namespace Residual

def bitLength (n : Nat) := if n = 0 then 0 else n.log2 + 1
def leastBits (a b c d e p : Nat) := bitLength (peak a b c d e - 1) - p

private theorem bit_test (M p r : Nat) :
    M ≤ 2^(p+r) ↔ bitLength (M-1) - p ≤ r := by
  unfold bitLength
  split
  · have := Nat.two_pow_pos (p+r)
    omega
  · next h =>
    have := Nat.log2_lt (k:=p+r) h
    omega

/-- There is one equally likely outcome for each r-bit string, indexed
by its unsigned value in [0, 2^r). Values beyond this range are unused. -/
def totalOn (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => totalOn f i + f i

/-- An upward choice adds one grid step to the lower endpoint. -/
def draw (p x : Nat) (up : Nat → Bool) (i : Nat) :=
  let u := 2 ^ shift p x
  (x - x % u) + if up i then u else 0

/-- Exact inputs stay exact and the arithmetic mean of all draws is x. -/
def Unbiased (p r x : Nat) (up : Nat → Bool) :=
  (x % 2 ^ shift p x = 0 → ∀ i, i < 2^r → up i = false) ∧
  totalOn (draw p x up) (2^r) = x * 2^r

private def countUp (up : Nat → Bool) := totalOn (fun i => if up i then 1 else 0)

private theorem count_le (up : Nat → Bool) (n : Nat) : countUp up n ≤ n := by
  unfold countUp
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [totalOn]
    split <;> omega

private theorem cutoff_count (m n : Nat) :
    countUp (fun i => decide (i < m)) n = min n m := by
  unfold countUp
  induction n with
  | zero => simp [totalOn]
  | succ n ih =>
    rw [totalOn, ih]
    simp only [decide_eq_true_eq]
    split <;> omega

private theorem sum_draw (p x : Nat) (up : Nat → Bool) (n : Nat) :
    totalOn (draw p x up) n =
      (x - x % 2 ^ shift p x) * n + countUp up n * 2 ^ shift p x := by
  unfold countUp
  induction n with
  | zero => simp [totalOn]
  | succ n ih =>
    rw [totalOn, ih, totalOn, Nat.mul_succ, Nat.add_mul]
    simp only [draw]
    split <;> simp only [Nat.one_mul, Nat.zero_mul] <;> omega

private theorem mean_iff (p x : Nat) (up : Nat → Bool) (n : Nat) :
    totalOn (draw p x up) n = x * n ↔
      x % 2 ^ shift p x * n = countUp up n * 2 ^ shift p x := by
  rw [sum_draw]
  have h := Nat.sub_add_cancel (Nat.mod_le x (2 ^ shift p x))
  have t := congrArg (fun m => m * n) h
  dsimp only at t
  rw [Nat.add_mul] at t
  omega

/-- Necessity counts all upward draws of an arbitrary rule.
For sufficiency use the first m strings for the upper endpoint. -/
theorem sample_iff (p r x : Nat) : (∃ up, Unbiased p r x up) ↔ Budget p r x := by
  constructor
  · rintro ⟨up,_,h⟩
    exact ⟨_,count_le up _,(mean_iff _ _ _ _).mp h⟩
  · rintro ⟨m,le,h⟩
    refine ⟨fun i => decide (i < m),?_,?_⟩
    · intro ex i _
      rw [ex, Nat.zero_mul] at h
      have hm : m = 0 := Nat.mul_right_cancel (Nat.two_pow_pos (shift p x))
        (by rw [Nat.zero_mul]; exact h.symm)
      simp [hm]
    · rw [mean_iff,cutoff_count,Nat.min_eq_right le]
      exact h

def Sampler (a b c d e p r : Nat) :=
  ∃ rule : Nat → Nat → Bool, ∀ x, Input a b c d e x → Unbiased p r x (rule x)

theorem sampler_iff (a b c d e p r : Nat) :
    Sampler a b c d e p r ↔ ∀ x, Input a b c d e x → Budget p r x := by
  constructor
  · rintro ⟨rule,h⟩ x hx
    exact (sample_iff _ _ _).mp ⟨rule x,h x hx⟩
  · intro h
    have ok (x : Nat) : ∃ up, Input a b c d e x → Unbiased p r x up := by
      by_cases hx : Input a b c d e x
      · obtain ⟨up,hu⟩ := (sample_iff _ _ _).mpr (h x hx)
        exact ⟨up,fun _ => hu⟩
      · exact ⟨fun _ => false,fun g => (hx g).elim⟩
    exact ⟨fun x => Classical.choose (ok x),fun x => Classical.choose_spec (ok x)⟩

theorem mixed_minimum {a b c d e p : Nat} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hc : 2 ≤ c) (hp : 1 ≤ p) (al : d=0 ∨ e=0) (r : Nat) :
    ((∀ x, Input a b c d e x → Both p r x) ↔ leastBits a b c d e p ≤ r) ∧
    (Sampler a b c d e p r ↔ leastBits a b c d e p ≤ r) := by
  rw [sampler_iff,faithful ha hb hc hp al,stochastic ha hb hc hp al]
  exact ⟨bit_test ..,bit_test ..⟩

#print axioms sample_iff
#print axioms sampler_iff
#print axioms mixed_minimum

/-- The extremal odd magnitude is obtained by addition of positive terms. -/
def PositiveInput (a b c d e x : Nat) :=
  ∃ A B C, Sig a A ∧ Sig b B ∧ Sig c C ∧ x = A*B*2^d + C*2^e

private theorem positive_peak {a b c d e : Nat} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hc : 2 ≤ c) (al : d=0 ∨ e=0) :
    ∃ x, PositiveInput a b c d e x ∧ x%2=1 ∧ peak a b c d e ≤ x+1 := by
  obtain ⟨x,⟨A,B,C,u,v,w,h⟩,odd,close⟩ := near_peak ha hb hc al
  have hA := u.2
  have hB := v.2
  have hC := w.2
  have lo : 2 ≤ C := Nat.le_trans
    (Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ c-1 by omega)) w.1
  have pc : C*2^e ≤ (2^c-1)*2^e := Nat.mul_le_mul_right _ (by omega)
  have pab : A*B*2^d ≤ (2^a-1)*(2^b-1)*2^d :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
  have posab : 0 < A*B*2^d := Nat.mul_pos (Nat.mul_pos
    (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) u.1)
    (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) v.1)) (Nat.two_pow_pos _)
  have posc : 0 < C*2^e := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  refine ⟨x,⟨A,B,C,u,v,w,?_⟩,odd,close⟩
  unfold peak at close
  omega

theorem positive_sharp {a b c d e p : Nat} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hc : 2 ≤ c) (al : d=0 ∨ e=0) :
    ∃ x, PositiveInput a b c d e x ∧ ∀ r, r < leastBits a b c d e p →
      ¬ Both p r x ∧ ¬ ∃ up, Unbiased p r x up := by
  obtain ⟨x,h,odd,close⟩ := positive_peak ha hb hc al
  refine ⟨x,h,fun r lt => ?_⟩
  rw [sample_iff, budget_iff, both_iff]
  suffices g : ¬ Word (p+r) x from ⟨g,g⟩
  rintro ⟨m,j,small,rfl⟩
  have eq : j = 0 := by
    cases j with
    | zero => rfl
    | succ j => rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_mod] at odd; simp at odd
  subst j
  simp only [Nat.pow_zero,Nat.mul_one] at close
  exact (Nat.not_le.mpr lt) ((bit_test _ _ _).mp (by omega))

private theorem two_test {d e r : Nat} (al : d=0 ∨ e=0) :
    peak 2 2 2 d e ≤ 2^(2+r) ↔ oddWidth 2 d e ≤ r := by
  have test (t : Nat) (lo : 2^(1+t) < peak 2 2 2 d e)
      (hi : peak 2 2 2 d e ≤ 2^(2+t)) :
      peak 2 2 2 d e ≤ 2^(2+r) ↔ t ≤ r := by
    constructor
    · intro h
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_lt_of_le lo h)
      omega
    · intro h
      exact Nat.le_trans hi (Nat.pow_le_pow_right (by decide) (by omega))
  apply test
  all_goals
    unfold peak oddWidth
    rcases al with h|h
    · subst d
      by_cases he : 4 ≤ e
      · have h := Nat.pow_le_pow_right (n:=2) (by decide) he
        simp only [if_neg (show ¬ e ≤ 1 by omega),if_neg (show ¬ e ≤ 2 by omega),
          if_neg (show ¬ e < 2+2 by omega),Nat.pow_add]
        omega
      · rcases (show e=0 ∨ e=1 ∨ e=2 ∨ e=3 by omega) with h|h|h|h <;> subst e <;> decide
    · subst e
      simp only [if_pos (show 0 ≤ 1 by decide),Nat.pow_add]
      have := Nat.two_pow_pos d
      omega

theorem equal_budgets {p d e r : Nat} (hp : 2 ≤ p) (al : d=0 ∨ e=0) :
    ((∀ x, Input p p p d e x → Both p r x) ↔ oddWidth p d e ≤ r) ∧
    (Sampler p p p d e p r ↔ oddWidth p d e ≤ r) := by
  rw [sampler_iff]
  rcases Nat.eq_or_lt_of_le hp with h|h
  · subst p
    rw [faithful hp hp hp (by decide) al, stochastic hp hp hp (by decide) al]
    exact ⟨two_test al,two_test al⟩
  · exact ⟨faithful_equal h al,stochastic_equal h al⟩

theorem faithful_windows {p d e : Nat} (hp : 2 ≤ p) (al : d=0 ∨ e=0) :
    ((∀ x, Input p p p d e x → Both p p x) ↔ d=0 ∧ e ≤ 1) ∧
    (Sampler p p p d e p p ↔ d=0 ∧ e ≤ 1) := by
  rw [(equal_budgets hp al).1,(equal_budgets hp al).2]
  unfold oddWidth
  repeat' first | split | omega

#print axioms positive_sharp
#print axioms equal_budgets
#print axioms faithful_windows

/-- Convert trailing-bit exponents to the exponents of the leading bits. -/
theorem leading_shift (a b c : Nat) (i j l : Int) :
    l - i - j = (l + c - 1) - (i + a - 1) - (j + b - 1) + a + b - c - 1 := by
  omega

/-- A row gives the inclusive shift interval [-D,E] and leading-exponent
interval [lo,hi]. Both criteria cover arbitrarily large exponents. -/
def FormatRow (a D E : Nat) (lo hi : Int) :=
  ∀ (i j l : Int),
    let k := l-i-j
    let Δ := (l+24-1) - (i+a-1) - (j+a-1)
    let d := (-k).toNat
    let e := k.toNat
    ((∀ x, Input a a 24 d e x → Both 24 24 x) ↔ -(D:Int) ≤ k ∧ k ≤ E) ∧
    (Sampler a a 24 d e 24 24 ↔ -(D:Int) ≤ k ∧ k ≤ E) ∧
    (-(D:Int) ≤ k ∧ k ≤ E ↔ lo ≤ Δ ∧ Δ ≤ hi)

private theorem monotone_peak (a : Nat) {d e d' e' : Nat} (hd : d ≤ d') (he : e ≤ e') :
    peak a a 24 d e ≤ peak a a 24 d' e' :=
  Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hd))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he))

private theorem row {a D E : Nat} {lo hi : Int} (ha : 2 ≤ a)
    (okD : peak a a 24 D 0 ≤ 2^48) (badD : 2^48 < peak a a 24 (D+1) 0)
    (okE : peak a a 24 0 E ≤ 2^48) (badE : 2^48 < peak a a 24 0 (E+1))
    (hl : lo = -(D:Int) + 25 - 2*a) (hh : hi = (E:Int) + 25 - 2*a) :
    FormatRow a D E lo hi := by
  intro i j l
  let k := l-i-j
  let d := (-k).toNat
  let e := k.toNat
  have al : d=0 ∨ e=0 := by unfold d e; omega
  have crit : peak a a 24 d e ≤ 2^48 ↔ -(D:Int) ≤ k ∧ k ≤ E := by
    constructor
    · intro h
      have hd : d ≤ D := Nat.le_of_not_gt fun lt =>
        Nat.not_lt_of_ge h (Nat.lt_of_lt_of_le badD (monotone_peak a lt (Nat.zero_le _)))
      have he : e ≤ E := Nat.le_of_not_gt fun lt =>
        Nat.not_lt_of_ge h (Nat.lt_of_lt_of_le badE (monotone_peak a (Nat.zero_le _) lt))
      unfold d at hd
      unfold e at he
      omega
    · intro h
      rcases al with z|z
      · exact Nat.le_trans (monotone_peak a (Nat.le_of_eq z) (by unfold e; omega)) okE
      · exact Nat.le_trans (monotone_peak a (by unfold d; omega) (Nat.le_of_eq z)) okD
  dsimp only
  rw [sampler_iff, faithful ha ha (by decide) (by decide) al,
    stochastic ha ha (by decide) (by decide) al]
  exact ⟨crit,crit,by omega⟩

theorem format_table :
    FormatRow 3 42 24 (-23) 43 ∧ FormatRow 4 40 24 (-23) 41 ∧
    FormatRow 8 32 24 (-23) 33 ∧ FormatRow 11 26 24 (-23) 27 ∧
    FormatRow 24 0 1 (-23) (-22) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals apply row <;> decide

#print axioms leading_shift
#print axioms format_table
end Residual
