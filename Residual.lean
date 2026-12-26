import Std

/-!
Binary arithmetic on a common integer lattice. An overall sign and
power-of-two factor are suppressed. No exponent limits.
-/
namespace Residual

/-- A magnitude expressible with at most w significant bits. -/
def Word (w x : Nat) : Prop := ∃ m e : Nat, m < 2^w ∧ x = m * 2^e

/-- Shift to keep p leading bits, zero for integers of at most p bits. -/
def shift (p x : Nat) := x.log2 + 1 - p

/-- For a nonintegral grid position both neighbors are possible.
At a grid point only the zero error occurs. -/
def Both (p r x : Nat) : Prop :=
  let u := 2 ^ shift p x
  let z := x % u
  Word r z ∧ (z ≠ 0 → Word r (u - z))

/-- An event on 2^r equiprobable strings with the required up probability. -/
def Budget (p r x : Nat) : Prop :=
  let u := 2 ^ shift p x
  ∃ n : Nat, n ≤ 2^r ∧ (x % u) * 2^r = n * u

private theorem from_grid {z r e : Nat} (hd : 2^e ∣ z) (hlt : z < 2^(r+e)) :
    Word r z := by
  rw [Nat.pow_add] at hlt
  exact ⟨z / 2^e, e, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos e)).mpr hlt,
    (Nat.div_mul_cancel hd).symm⟩

private theorem large_word {r z j : Nat} (hz : Word r z) (h : 2^j ≤ z+z) :
    2^(j-r) ∣ z := by
  obtain ⟨m,e,hm,rfl⟩ := hz
  have t : m * 2^e < 2^(r+e) := by
    rw [Nat.pow_add]
    exact (Nat.mul_lt_mul_right (Nat.two_pow_pos e)).mpr hm
  have b : 2^j < 2^(r+e+1) := by rw [Nat.pow_succ]; omega
  have k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp b
  exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (show j-r ≤ e by omega))
    (Nat.dvd_mul_left _ _)

/-- The usual significand criterion, including x = 0. -/
theorem word_iff (r x : Nat) : Word r x ↔ 2^(shift r x) ∣ x := by
  unfold shift
  by_cases hx : x = 0
  · subst x
    exact ⟨fun _ => Nat.dvd_zero _, fun _ => ⟨0,0,Nat.two_pow_pos _, by simp⟩⟩
  constructor
  · intro hw
    apply large_word hw
    rw [Nat.pow_succ]
    have := Nat.log2_self_le hx
    omega
  · intro hd
    apply from_grid hd
    exact Nat.lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_right (by decide) (by omega))

private theorem both_grid (r x j : Nat) :
    (Word r (x % 2^j) ∧ (x % 2^j ≠ 0 → Word r (2^j - x % 2^j))) ↔
    2^(j-r) ∣ x := by
  have du := Nat.pow_dvd_pow 2 (show j-r ≤ j by omega)
  rw [← Nat.dvd_mod_iff du]
  have lt := Nat.mod_lt x (Nat.two_pow_pos j)
  constructor
  · rintro ⟨l,h⟩
    by_cases z : x % 2^j = 0
    · rw [z]; exact Nat.dvd_zero _
    by_cases s : 2^j ≤ x % 2^j + x % 2^j
    · exact large_word l s
    have d : 2^(j-r) ∣ 2^j - x % 2^j := large_word (h z) (by omega)
    have a := Nat.dvd_sub du d
    rwa [show 2^j - (2^j - x % 2^j) = x % 2^j by omega] at a
  · intro hd
    have b : 2^j ≤ 2^(r+(j-r)) := Nat.pow_le_pow_right (by decide) (by omega)
    exact ⟨from_grid hd (by omega), fun h => from_grid (Nat.dvd_sub du hd) (by omega)⟩

/-- At any exact magnitude both residuals fit iff the exact value fits p+r bits. -/
theorem both_iff (p r x : Nat) : Both p r x ↔ Word (p+r) x := by
  unfold Both
  rw [both_grid, word_iff]
  unfold shift
  rw [Nat.sub_sub]

private theorem budget_grid (r x j : Nat) :
    (∃ n : Nat, n ≤ 2^r ∧ (x % 2^j) * 2^r = n * 2^j) ↔ 2^(j-r) ∣ x := by
  rw [← Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 (show j-r ≤ j by omega))]
  have eq : 2^(j-r) ∣ x % 2^j ↔ 2^j ∣ x % 2^j * 2^r := by
    by_cases h : r ≤ j
    · have e : 2^(j-r) * 2^r = 2^j := by rw [← Nat.pow_add, Nat.sub_add_cancel h]
      constructor
      · intro d
        obtain ⟨t,ht⟩ := d
        refine ⟨t, ?_⟩
        rw [ht, Nat.mul_right_comm, e]
      · intro d
        apply Nat.dvd_of_mul_dvd_mul_right (Nat.two_pow_pos r)
        rwa [e]
    · rw [show j-r=0 by omega, Nat.pow_zero]
      exact ⟨fun _ => Nat.dvd_trans (Nat.pow_dvd_pow 2 (show j ≤ r by omega))
        (Nat.dvd_mul_left _ _), fun _ => Nat.one_dvd _⟩
  rw [eq]
  constructor
  · rintro ⟨n,_,hn⟩
    exact ⟨n, by rw [hn, Nat.mul_comm]⟩
  · intro d
    refine ⟨_, ?_, (Nat.div_mul_cancel d).symm⟩
    apply Nat.le_of_lt
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos j), Nat.mul_comm (2^r)]
    exact (Nat.mul_lt_mul_right (Nat.two_pow_pos r)).mpr (Nat.mod_lt _ (Nat.two_pow_pos _))

theorem budget_iff (p r x : Nat) : Budget p r x ↔ Word (p+r) x := by
  unfold Budget
  rw [budget_grid, word_iff]
  unfold shift
  rw [Nat.sub_sub]


/-- All normalized significands of the specified width. -/
def Sig (w m : Nat) : Prop := 2^(w-1) ≤ m ∧ m < 2^w

/-- After scaling to the finer lattice, d = 0 or e = 0.
These three alternatives are the magnitudes for equal and opposite signs. -/
def Input (a b c d e x : Nat) : Prop :=
  ∃ A B C : Nat, Sig a A ∧ Sig b B ∧ Sig c C ∧
    (x = A*B*2^d + C*2^e ∨ x + C*2^e = A*B*2^d ∨ x + A*B*2^d = C*2^e)

/-- Maximum aligned magnitude. -/
def peak (a b c d e : Nat) :=
  (2^a-1)*(2^b-1)*2^d + (2^c-1)*2^e

private theorem top {w : Nat} (hw : 2 ≤ w) :
    Sig w (2^w-1) ∧ Sig w (2^w-2) ∧ (2^w-1)%2 = 1 := by
  have h : 2^w = 2^(w-1)*2 := by
    rw [← Nat.pow_succ, show (w-1).succ = w by omega]
  have l := Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ w-1 by omega)
  unfold Sig
  omega

theorem upper {a b c d e x : Nat} (h : Input a b c d e x) :
    x ≤ peak a b c d e := by
  obtain ⟨A,B,C,ha,hb,hc,hs⟩ := h
  unfold Sig at *
  have h1 := Nat.mul_le_mul_right (2^d)
    (Nat.mul_le_mul (show A ≤ 2^a-1 by omega) (show B ≤ 2^b-1 by omega))
  have h2 := Nat.mul_le_mul_right (2^e) (show C ≤ 2^c-1 by omega)
  unfold peak
  omega

private theorem same {a b c d e A B C : Nat}
    (ha : Sig a A) (hb : Sig b B) (hc : Sig c C) :
    Input a b c d e (A*B*2^d + C*2^e) := by
  exact ⟨A,B,C,ha,hb,hc,Or.inl rfl⟩

private theorem odd_mul {u v : Nat} (hu : u%2=1) (hv : v%2=1) :
    (u*v)%2=1 := by rw [Nat.mul_mod, hu, hv]

private theorem even_shift (u v : Nat) : (u*2^(v+1))%2 = 0 := by
  rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_mod]
  simp

/-- An odd same-sign input is within one lattice unit of the maximum. -/
theorem near_peak {a b c d e : Nat} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hc : 2 ≤ c) (align : d=0 ∨ e=0) :
    ∃ x, Input a b c d e x ∧ x%2=1 ∧ peak a b c d e ≤ x+1 := by
  have ⟨a1,_,ao⟩ := top ha
  have ⟨b1,_,bo⟩ := top hb
  have ⟨c1,c2,co⟩ := top hc
  have po := odd_mul ao bo
  unfold peak
  cases d with
  | zero =>
    cases e with
    | zero =>
      refine ⟨_, same a1 b1 c2, ?_, ?_⟩
      · simp only [Nat.pow_zero, Nat.mul_one]
        omega
      · simp only [Nat.pow_zero, Nat.mul_one]
        omega
    | succ t =>
      refine ⟨_, same a1 b1 c1, ?_, by omega⟩
      simp only [Nat.pow_zero, Nat.mul_one]
      have := even_shift (2^c-1) t
      omega
  | succ t =>
    have h : e = 0 := by omega
    subst e
    refine ⟨_, same a1 b1 c1, ?_, by omega⟩
    simp only [Nat.pow_zero, Nat.mul_one]
    have := even_shift ((2^a-1)*(2^b-1)) t
    omega

private theorem odd_small {x w : Nat} (h : Word w x) (ho : x%2=1) :
    x < 2^w := by
  obtain ⟨m,e,lt,rfl⟩ := h
  cases e with
  | zero => simpa using lt
  | succ t => have := even_shift m t; omega

/-- Sharp mixed-precision criterion, parameterized by the pointwise query. -/
theorem uniform {a b c d e p r : Nat} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hc : 2 ≤ c) (hp : 1 ≤ p) (align : d=0 ∨ e=0)
    {Q : Nat → Prop} (hq : ∀ x, Q x ↔ Word (p+r) x) :
    (∀ x, Input a b c d e x → Q x) ↔ peak a b c d e ≤ 2^(p+r) := by
  constructor
  · intro all
    obtain ⟨x,hx,ho,lo⟩ := near_peak ha hb hc align
    have := odd_small ((hq x).mp (all x hx)) ho
    omega
  · intro bound x hx
    apply (hq x).mpr
    have h := Nat.le_trans (upper hx) bound
    rcases Nat.eq_or_lt_of_le h with he | hl
    · exact ⟨1,p+r,(Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr
        (show 0 < p+r by omega), by simpa using he⟩
    · exact ⟨x,0,hl,by simp⟩

theorem faithful {a b c d e p r : Nat} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hc : 2 ≤ c) (hp : 1 ≤ p) (align : d=0 ∨ e=0) :
    (∀ x, Input a b c d e x → Both p r x) ↔ peak a b c d e ≤ 2^(p+r) :=
  uniform ha hb hc hp align (both_iff p r)

theorem stochastic {a b c d e p r : Nat} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hc : 2 ≤ c) (hp : 1 ≤ p) (align : d=0 ∨ e=0) :
    (∀ x, Input a b c d e x → Budget p r x) ↔ peak a b c d e ≤ 2^(p+r) :=
  uniform ha hb hc hp align (budget_iff p r)

end Residual

namespace Residual
/- Each row certifies an upper bound and two same-sign inputs.
U and W are two to the claimed widths for odd and nearest respectively. -/
private def Cell (N D E U A B C q z : Nat) : Prop :=
  N ≤ 2*A ∧ A < N ∧ N ≤ 2*B ∧ B < N ∧ N ≤ 2*C ∧ C < N ∧
  N ≤ 2*q ∧ q < N ∧ A*B*D+C*E = q*U+z ∧ z%2 = 1 ∧ z < U

private def Row (N D E U W : Nat) : Prop :=
  (∃ m, m+1=N ∧ m*m*D+m*E < N*U) ∧ U%2=0 ∧
  (U ≤ 2*W ∨ (D=1 ∧ E=U ∧ N*N ≤ W)) ∧
  (∃ A B C q z, Cell N D E U A B C q z ∧
    ((q%2=1 ∧ U ≤ 2*z) ∨ (q%2=0 ∧ 2*z ≤ U))) ∧
  (∃ A B C q z, Cell N D E U A B C q z ∧ W ≤ 2*z ∧ 2*z+W ≤ 2*U)

-- Expand products into nonnegative monomials before linear arithmetic.
local macro "check_row" : tactic =>
  `(tactic| all_goals
    simp only [Cell, true_and, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one,
      Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.reduceMul]
    <;> (try simp only [← Nat.mul_assoc])
    <;> omega)

section
set_option maxHeartbeats 1500000
private theorem rowNeg (t j : Nat) :
    Row (8*t+8) (2*j+2) 1 ((8*t+8)*(2*j+2)) ((8*t+8)*(j+1)) := by
  refine ⟨⟨8*t+7, ?_, ?_⟩, ?_, Or.inl ?_,
    ⟨8*t+7,8*t+7,8*t+5,8*t+6,(2*j+2)+(8*t+5),?_,Or.inr ⟨?_,?_⟩⟩,
    ⟨8*t+7,6*t+5,4*t+5,6*t+4,(2*t+3)*(2*j+2)+(4*t+5),?_,?_,?_⟩⟩
  check_row

private theorem rowZero (t : Nat) :
    Row (8*t+8) 1 1 (8*t+8) (4*t+4) := by
  refine ⟨⟨8*t+7, ?_, ?_⟩, ?_, Or.inl ?_,
    ⟨8*t+6,8*t+7,8*t+5,8*t+5,8*t+7,?_,Or.inl ⟨?_,?_⟩⟩,
    ⟨8*t+7,8*t+7,4*t+4,8*t+6,4*t+5,?_,?_,?_⟩⟩
  check_row

private theorem rowOne (t : Nat) :
    Row (8*t+8) 1 2 (8*t+8) (4*t+4) := by
  refine ⟨⟨8*t+7, ?_, ?_⟩, ?_, Or.inl ?_,
    ⟨8*t+7,8*t+7,8*t+7,8*t+7,8*t+7,?_,Or.inl ⟨?_,?_⟩⟩,
    ⟨8*t+7,8*t+7,6*t+6,8*t+7,4*t+5,?_,?_,?_⟩⟩
  check_row

private theorem rowTwo (t : Nat) :
    Row (8*t+8) 1 4 (2*(8*t+8)) (8*t+8) := by
  refine ⟨⟨8*t+7, ?_, ?_⟩, ?_, Or.inl ?_,
    ⟨8*t+7,8*t+7,4*t+4,4*t+4,1,?_,Or.inr ⟨?_,?_⟩⟩,
    ⟨8*t+7,8*t+7,6*t+6,4*t+4,8*t+9,?_,?_,?_⟩⟩
  check_row

private theorem rowMid (h t : Nat) :
    let n := (8*h+8)*(t+1)
    Row n 1 (8*h+8) (2*n) n := by
  let m := (8*h+8)*t+8*h+7
  let v := (4*h+4)*(t+1)
  refine ⟨⟨m, ?_, ?_⟩, ?_, Or.inl ?_,
    ⟨m,m,v+2*(t+1),v+2*h+2,1,?_,Or.inr ⟨?_,?_⟩⟩,
    ⟨m,m,v+(t+1),v+2*h+1,m+2,?_,?_,?_⟩⟩
  all_goals dsimp only [m,v]
  check_row

private theorem rowNext (t : Nat) :
    Row (8*t+8) 1 (2*(8*t+8)) (4*(8*t+8)) (2*(8*t+8)) := by
  refine ⟨⟨8*t+7, ?_, ?_⟩, ?_, Or.inl ?_,
    ⟨8*t+7,8*t+7,8*t+5,6*t+4,1,?_,Or.inr ⟨?_,?_⟩⟩,
    ⟨8*t+7,8*t+7,8*t+6,6*t+4,16*t+17,?_,?_,?_⟩⟩
  check_row

private theorem rowHigh (h t : Nat) :
    let n := (4*h+4)*(t+2)
    let e := n*(4*h+4)
    Row n 1 e (2*e) e := by
  let m := (4*h+4)*t+8*h+7
  let v := (2*h+2)*(t+2)
  let c := (4*h+3)*(t+2)+1
  let z := (4*h+4)*(t+2)*(4*h+2)+1
  refine ⟨⟨m, ?_, ?_⟩, ?_, Or.inl ?_,
    ⟨m,m,c,v,z,?_,Or.inr ⟨?_,?_⟩⟩,
    ⟨m,m,c,v,z,?_,?_,?_⟩⟩
  all_goals dsimp only [m,v,c,z]
  check_row

private theorem rowSquare (t : Nat) :
    let n := 8*t+8
    Row n 1 (n*n) (n*n) (n*(4*t+4)) := by
  refine ⟨⟨8*t+7, ?_, ?_⟩, ?_, Or.inl ?_,
    ⟨8*t+7,8*t+7,8*t+7,8*t+7,(8*t+7)*(8*t+7),?_,Or.inl ⟨?_,?_⟩⟩,
    ⟨4*t+5,4*t+5,4*t+4,4*t+4,(4*t+5)*(4*t+5),?_,?_,?_⟩⟩
  check_row

private theorem rowFar (t j : Nat) :
    let n := 8*t+8
    let e := n*n*(j+2)
    Row n 1 e e (n*n) := by
  refine ⟨⟨8*t+7, ?_, ?_⟩, ?_, Or.inr ⟨rfl,rfl,Nat.le_refl _⟩,
    ⟨8*t+7,8*t+7,8*t+6,8*t+6,(8*t+7)*(8*t+7),?_,Or.inr ⟨?_,?_⟩⟩,
    ⟨8*t+7,8*t+7,4*t+4,4*t+4,(8*t+7)*(8*t+7),?_,?_,?_⟩⟩
  check_row
end


/-- Claimed widths for equal p-bit inputs and head, d=0 or e=0. -/
def oddWidth (p d e : Nat) : Nat :=
  if e ≤ 1 then p+d else if e ≤ p then p+1 else if e < p+p then e+1 else e

def nearWidth (p d e : Nat) : Nat :=
  if p+p < e then p+p else oddWidth p d e - 1

private theorem factor {p j : Nat} (h : j ≤ p) :
    2^p = 2^j * 2^(p-j) := by rw [← Nat.pow_add, Nat.add_sub_of_le h]

private theorem oct {p : Nat} (h : 3 ≤ p) :
    ∃ t, 2^p = 8*t+8 ∧ 2^(p-1) = 4*t+4 := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (Nat.two_pow_pos (p-3))
  have a := factor h
  have b := factor (show 2 ≤ p-1 by omega)
  rw [show p-1-2=p-3 by omega] at b
  exact ⟨t, by omega⟩

private theorem table {p d e : Nat} (hp : 3 ≤ p) (al : d=0 ∨ e=0) :
    Row (2^p) (2^d) (2^e) (2^oddWidth p d e) (2^nearWidth p d e) := by
  obtain ⟨t,ht,ht'⟩ := oct hp
  unfold nearWidth oddWidth
  by_cases hd : 0 < d
  · have : e=0 := by omega
    subst e
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (Nat.two_pow_pos (d-1))
    have dh := factor (show 1 ≤ d from hd)
    have dh' : 2^d = 2*j+2 := by omega
    simp only [if_pos (show 0 ≤ 1 by decide), if_neg (show ¬p+p < 0 by omega),
      Nat.pow_zero, show p+d-1=p+(d-1) by omega, Nat.pow_add, ht, dh',
      show 2^(d-1)=j+1 by omega]
    exact rowNeg t j
  have : d=0 := by omega
  subst d
  simp only [Nat.pow_zero, Nat.add_zero]
  by_cases small : e ≤ 1
  · rw [if_pos small, if_neg (by omega : ¬p+p < e), ht, ht']
    rcases (show e=0 ∨ e=1 by omega) with h | h
    · subst e; exact rowZero t
    · subst e; exact rowOne t
  rw [if_neg small]
  by_cases mid : e ≤ p
  · rw [if_pos mid, if_neg (by omega : ¬p+p < e), Nat.add_sub_cancel, Nat.pow_succ,
        Nat.mul_comm (2^p) 2]
    by_cases b : e=2
    · subst e; rw [ht]; exact rowTwo t
    obtain ⟨h,he,_⟩ := oct (show 3 ≤ e by omega)
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (Nat.two_pow_pos (p-e))
    rw [factor mid, he, show 2^(p-e)=u+1 by omega]
    exact rowMid h u
  rw [if_neg mid]
  by_cases hi : e < p+p
  · rw [if_pos hi, if_neg (by omega : ¬p+p < e), Nat.add_sub_cancel, Nat.pow_succ,
        Nat.mul_comm (2^e) 2]
    by_cases b : e=p+1
    · subst e
      rw [Nat.pow_succ, Nat.mul_comm (2^p), ← Nat.mul_assoc, ht]
      exact rowNext t
    obtain ⟨h,hh⟩ := Nat.exists_eq_add_of_le (Nat.two_pow_pos (e-p-2))
    have h4 := factor (show 2 ≤ e-p by omega)
    have hx : 2^(e-p) = 4*h+4 := by omega
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le
      (Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ p-(e-p) by omega))
    have hn := factor (show e-p ≤ p by omega)
    rw [hx, show 2^(p-(e-p))=u+2 by omega] at hn
    rw [factor (show p ≤ e by omega), hx, hn]
    exact rowHigh h u
  rw [if_neg hi]
  by_cases b : p+p < e
  · rw [if_pos b]
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le
      (Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ e-(p+p) by omega))
    rw [factor (show p+p ≤ e by omega), Nat.pow_add, ht,
        show 2^(e-(p+p))=u+2 by omega]
    exact rowFar t u
  rw [if_neg b, show e=p+p by omega, show p+p-1=p+(p-1) by omega,
      Nat.pow_add, Nat.pow_add, ht, ht']
  exact rowSquare t


/-- Magnitude of the round-to-odd error. The only inexact case with
an even lower significand uses the upper neighbor. -/
def oddError (p x : Nat) :=
  let u := 2 ^ shift p x
  let z := x % u
  if z=0 ∨ (x/u)%2=1 then z else u-z

/-- Magnitude independent of how nearest ties are broken. -/
def nearError (p x : Nat) :=
  let u := 2 ^ shift p x
  let z := x % u
  min z (u-z)

private theorem fits {x r : Nat} (h : x < 2^r) : Word r x :=
  ⟨x,0,h,by simp⟩

private theorem wide {z f r : Nat} (ho : z%2=1) (h : 2^f ≤ 2*z)
    (fit : Word r z) : f ≤ r := by
  have hz := odd_small fit ho
  have t : 2^f < 2^(r+1) := by rw [Nat.pow_succ]; omega
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp t
  omega

private theorem normalized {p m : Nat} (hp : 2 ≤ p) (h : 2^p ≤ 2*m) (l : m < 2^p) :
    Sig p m := by
  have a : 2^p = 2^(p-1)*2 := by
    rw [← Nat.pow_succ, show (p-1).succ=p by omega]
  exact ⟨by omega,l⟩

private theorem cell_valid {p d e f A B C q z : Nat}
    (hp : 2 ≤ p) (h : Cell (2^p) (2^d) (2^e) (2^f) A B C q z) :
    let x := A*B*2^d+C*2^e
    Input p p p d e x ∧ shift p x = f ∧ x / 2^f = q ∧ x % 2^f = z ∧
    z%2=1 ∧ z < 2^f := by
  obtain ⟨a,b,c,g,i,j,l,u,eq,zo,zu⟩ := h
  refine ⟨same (normalized hp a b) (normalized hp c g) (normalized hp i j),
    ?_,?_,?_,zo,zu⟩
  · have lo := Nat.mul_le_mul_right (2^f) (normalized hp l u).1
    have hi := Nat.mul_le_mul_right (2^f) (show q+1 ≤ 2^p from u)
    rw [Nat.add_mul, Nat.one_mul] at hi
    rw [← Nat.pow_add, show p-1+f=p+f-1 by omega] at lo
    rw [← Nat.pow_add] at hi
    rw [eq]
    have nz : q*2^f+z ≠ 0 := by omega
    have h₁ := (Nat.log2_lt nz (k:=p+f)).mpr (by omega)
    have h₂ : ¬ (q*2^f+z).log2 < p+f-1 := by rw [Nat.log2_lt nz]; omega
    unfold shift
    omega
  · rw [eq, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos f),
        Nat.div_eq_of_lt zu, Nat.zero_add]
  · rw [eq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt zu]

private theorem lower_odd {p d e f g r : Nat} (hp : 2 ≤ p)
    (row : Row (2^p) (2^d) (2^e) (2^f) (2^g))
    (s : ∀ x, Input p p p d e x → Word r (oddError p x)) : f ≤ r := by
  obtain ⟨_,even,_,⟨A,B,C,q,z,h,hq⟩,_⟩ := row
  obtain ⟨hx,hs,hd,hm,ho,lt⟩ := cell_valid hp h
  have w := s _ hx
  unfold oddError at w
  simp only [hs, hd, hm] at w
  split at w
  · exact wide ho (by omega) w
  · exact wide (by omega) (by omega) w

private theorem lower_near {p d e f g r : Nat} (hp : 2 ≤ p)
    (row : Row (2^p) (2^d) (2^e) (2^f) (2^g))
    (s : ∀ x, Input p p p d e x → Word r (nearError p x)) : g ≤ r := by
  obtain ⟨_,even,_,_,A,B,C,q,z,h,h₁,h₂⟩ := row
  obtain ⟨hx,hs,_,hm,ho,lt⟩ := cell_valid hp h
  have w := s _ hx
  unfold nearError at w
  simp only [hs, hm, Nat.min_def] at w
  split at w
  · exact wide ho h₁ w
  · exact wide (by omega) (by omega) w

private theorem step_bound {p d e f g x : Nat} (hp : 2 ≤ p)
    (row : Row (2^p) (2^d) (2^e) (2^f) (2^g))
    (hx : Input p p p d e x) : shift p x ≤ f := by
  obtain ⟨m,hm,h⟩ := row.1
  rw [show m = 2^p-1 by omega, ← Nat.pow_add] at h
  have b : x < 2^(p+f) := Nat.lt_of_le_of_lt (upper hx) h
  unfold shift
  by_cases nz : x = 0
  · subst x; simp; omega
  have := (Nat.log2_lt nz).mpr b
  omega

private theorem upper_odd {p d e f g r : Nat} (hp : 2 ≤ p)
    (row : Row (2^p) (2^d) (2^e) (2^f) (2^g))
    (h : f ≤ r) (x) (hx : Input p p p d e x) : Word r (oddError p x) := by
  have := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_trans (step_bound hp row hx) h)
  have := Nat.mod_lt x (Nat.two_pow_pos (shift p x))
  apply fits
  unfold oddError
  dsimp only
  split <;> omega

-- If the grid contains the addend, nearest is no farther away than the product.
private theorem near_grid {u x a b : Nat} (h : u ∣ b)
    (s : x = a+b ∨ x+b=a ∨ x+a=b) : min (x%u) (u-x%u) ≤ a := by
  have hb := Nat.mod_eq_zero_of_dvd h
  have l := Nat.mod_le a u
  have lx := Nat.mod_le x u
  rcases s with h₁ | h₂ | h₃
  · subst x
    rw [Nat.add_mod, hb, Nat.add_zero, Nat.mod_mod]
    omega
  · omega
  · by_cases ha : x%u+a < u
    · have := Nat.mod_eq_zero_of_dvd h
      rw [← h₃, ← Nat.mod_add_mod, Nat.mod_eq_of_lt ha] at this
      omega
    · omega

private theorem upper_near {p d e f g r : Nat} (hp : 2 ≤ p) (hg : 1 ≤ g)
    (row : Row (2^p) (2^d) (2^e) (2^f) (2^g))
    (h : g ≤ r) (x) (hx : Input p p p d e x) : Word r (nearError p x) := by
  have hs := step_bound hp row hx
  have hr := Nat.pow_le_pow_right (n:=2) (by decide) h
  have hu := Nat.two_pow_pos (shift p x)
  have z := Nat.mod_lt x hu
  rcases row.2.2.1 with small | ⟨one,eq,cap⟩
  · have := Nat.pow_le_pow_right (n:=2) (by decide) hs
    have b : nearError p x ≤ 2^r := by unfold nearError; dsimp only; omega
    rcases Nat.eq_or_lt_of_le b with l | l
    · exact ⟨1,r,(Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr
        (show 0 < r by omega),by simpa using l⟩
    · exact fits l
  · obtain ⟨A,B,C,a,b,_,s⟩ := hx
    have du := Nat.pow_dvd_pow 2 hs
    rw [← eq] at du
    have t := near_grid (Nat.dvd_trans du (Nat.dvd_mul_left _ C)) s
    rw [one, Nat.mul_one] at t
    have h₁ := Nat.mul_le_mul_right B (Nat.le_of_lt a.2)
    have h₂ := Nat.mul_lt_mul_of_pos_left b.2 (Nat.two_pow_pos p)
    apply fits
    unfold nearError
    dsimp only
    omega


theorem odd_exact {p d e r : Nat} (hp : 3 ≤ p) (al : d=0 ∨ e=0) :
    (∀ x, Input p p p d e x → Word r (oddError p x)) ↔ oddWidth p d e ≤ r :=
  ⟨lower_odd (show 2 ≤ p by omega) (table hp al), upper_odd (show 2 ≤ p by omega) (table hp al)⟩

theorem nearest_exact {p d e r : Nat} (hp : 3 ≤ p) (al : d=0 ∨ e=0) :
    (∀ x, Input p p p d e x → Word r (nearError p x)) ↔ nearWidth p d e ≤ r := by
  have hg : 1 ≤ nearWidth p d e := by
    unfold nearWidth oddWidth
    repeat' first | split | omega
  exact ⟨lower_near (show 2 ≤ p by omega) (table hp al), upper_near (show 2 ≤ p by omega) hg (table hp al)⟩

theorem faithful_equal {p d e r : Nat} (hp : 3 ≤ p) (al : d=0 ∨ e=0) :
    (∀ x, Input p p p d e x → Both p r x) ↔ oddWidth p d e ≤ r := by
  constructor
  · intro h
    apply (odd_exact hp al).mp
    intro x hx
    have ⟨l,u⟩ := h x hx
    unfold oddError
    dsimp only
    split
    · exact l
    · exact u (by omega)
  · intro h
    apply (faithful (by omega) (by omega) (by omega) (by omega) al).mpr
    obtain ⟨m,hm,b⟩ := (table hp al).1
    unfold peak
    rw [Nat.pow_add, show 2^p-1=m by omega]
    exact Nat.le_trans (Nat.le_of_lt b)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h))

theorem stochastic_equal {p d e r : Nat} (hp : 3 ≤ p) (al : d=0 ∨ e=0) :
    (∀ x, Input p p p d e x → Budget p r x) ↔ oddWidth p d e ≤ r := by
  simp only [budget_iff, ← both_iff]
  exact faithful_equal hp al

theorem windows {p d e : Nat} (hp : 3 ≤ p) (al : d=0 ∨ e=0) :
    ((∀ x, Input p p p d e x → Word p (oddError p x)) ↔ d=0 ∧ e ≤ 1) ∧
    ((∀ x, Input p p p d e x → Word p (nearError p x)) ↔ d ≤ 1 ∧ e ≤ p) := by
  rw [odd_exact hp al, nearest_exact hp al]
  unfold nearWidth oddWidth
  repeat' first | split | omega

-- A nonempty instance, and opposite sides of a one-bit boundary.
example : Input 3 3 3 0 2 65 := by
  exact same (A:=7) (B:=7) (C:=4) (d:=0) (e:=2)
    (by unfold Sig; decide) (by unfold Sig; decide) (by unfold Sig; decide)
example : oddError 3 65 = 15 ∧ nearError 3 65 = 1 := by
  have a := (Nat.log2_lt (by decide : 65 ≠ 0) (k:=7)).mpr (by decide)
  have b : ¬ (65:Nat).log2 < 6 := by rw [Nat.log2_lt (by decide)]; decide
  have hi : (65:Nat).log2 = 6 := by omega
  unfold oddError nearError shift
  rw [hi]
  decide
example : ∀ x, Input 11 11 24 26 0 x → Both 24 24 x :=
  (faithful (by decide) (by decide) (by decide) (by decide) (by decide)).mpr (by decide)
example : ¬ ∀ x, Input 11 11 24 27 0 x → Both 24 24 x := by
  rw [faithful (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide

#print axioms both_iff
#print axioms budget_iff
#print axioms faithful
#print axioms stochastic
#print axioms odd_exact
#print axioms nearest_exact
#print axioms faithful_equal
#print axioms stochastic_equal
#print axioms windows



-- Two-bit words. Two exceptional alignments require a separate calculation.
private theorem tinyLeft (j : Nat) (even : (j+4)%2=0) :
    Row 4 (j+4) 1 (4*(j+4)) (2*(j+4)) := by
  refine ⟨⟨3, rfl, ?_⟩, ?_, Or.inl ?_,
    ⟨3,3,3,2,j+7,?_,Or.inr ⟨rfl,?_⟩⟩, ⟨3,3,3,2,j+7,?_,?_,?_⟩⟩
  all_goals (try simp only [Cell, true_and]) <;> omega

private theorem tinyRight (j : Nat) :
    Row 4 1 (j+32) (j+32) 16 ∨ (j+32)%2 ≠ 0 := by
  by_cases h : (j+32)%2 = 0
  · left
    refine ⟨⟨3,rfl,?_⟩, h, Or.inr ⟨rfl,rfl,Nat.le_refl _⟩,
      ⟨3,3,2,2,9,?_,Or.inr ⟨rfl,?_⟩⟩, ⟨3,3,2,2,9,?_,?_,?_⟩⟩
    all_goals (try simp only [Cell, true_and]) <;> omega
  · exact Or.inr h

private theorem tinyRows {d e : Nat} (al : d=0 ∨ e=0) (a : d ≠ 1) (b : e ≠ 3) :
    Row 4 (2^d) (2^e) (2^oddWidth 2 d e) (2^nearWidth 2 d e) := by
  by_cases l : 2 ≤ d
  · have : e=0 := by omega
    subst e
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le
      (Nat.pow_le_pow_right (n:=2) (by decide) l)
    have eq : 2^d = j+4 := by omega
    have u : oddWidth 2 d 0 = 2+d := rfl
    have w : nearWidth 2 d 0 = 1+d := by
      change 2+d-1=1+d
      omega
    rw [u,w,Nat.pow_add,Nat.pow_add,eq]
    apply tinyLeft j
    rw [← eq]
    exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (show 1 ≤ d by omega))
  have : d=0 := by omega
  subst d
  by_cases r : 5 ≤ e
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le
      (Nat.pow_le_pow_right (n:=2) (by decide) r)
    have eq : 2^e = j+32 := by omega
    have u : oddWidth 2 0 e = e := by unfold oddWidth; repeat' first | split | omega
    have w : nearWidth 2 0 e = 4 := by unfold nearWidth; rw [if_pos (by omega)]
    rw [u,w,eq]
    apply (tinyRight j).resolve_right
    rw [← eq]
    intro bad
    apply bad
    apply Nat.mod_eq_zero_of_dvd
    exact Nat.pow_dvd_pow 2 (show 1 ≤ e by omega)
  rcases (show e=0 ∨ e=1 ∨ e=2 ∨ e=4 by omega) with h | h | h | h <;> subst e
  · refine ⟨⟨3,rfl,?_⟩,?_,Or.inl ?_,⟨3,2,3,2,1,?_,Or.inr ⟨rfl,?_⟩⟩,
      ⟨3,3,2,2,3,?_,?_,?_⟩⟩
    all_goals (try unfold Cell) <;> decide
  · refine ⟨⟨3,rfl,?_⟩,?_,Or.inl ?_,⟨3,3,3,3,3,?_,Or.inl ⟨rfl,?_⟩⟩,
      ⟨3,3,3,3,3,?_,?_,?_⟩⟩
    all_goals (try unfold Cell) <;> decide
  · refine ⟨⟨3,rfl,?_⟩,?_,Or.inl ?_,⟨3,3,2,2,1,?_,Or.inr ⟨rfl,?_⟩⟩,
      ⟨3,3,3,2,5,?_,?_,?_⟩⟩
    all_goals (try unfold Cell) <;> decide
  · refine ⟨⟨3,rfl,?_⟩,?_,Or.inl ?_,⟨3,3,3,3,9,?_,Or.inl ⟨rfl,?_⟩⟩,
      ⟨3,3,2,2,9,?_,?_,?_⟩⟩
    all_goals (try unfold Cell) <;> decide

private theorem tinyLog {x : Nat} (h : x < 64) :
    x.log2 = if x < 2 then 0 else if x < 4 then 1 else if x < 8 then 2 else
      if x < 16 then 3 else if x < 32 then 4 else 5 := by
  by_cases z : x=0
  · subst x; simp
  have a := Nat.log2_lt z (k:=1)
  have b := Nat.log2_lt z (k:=2)
  have c := Nat.log2_lt z (k:=3)
  have d := Nat.log2_lt z (k:=4)
  have e := Nat.log2_lt z (k:=5)
  have f := Nat.log2_lt z (k:=6)
  repeat' first | split | omega

private theorem smallFactors {A B : Nat} (h : Sig 2 A) (l : Sig 2 B) :
    A*B=4 ∨ A*B=6 ∨ A*B=9 := by
  unfold Sig at *
  rcases (show A=2 ∨ A=3 by omega) with a | a <;> subst A <;> omega

private theorem tinyNeg {x : Nat} (hx : Input 2 2 2 1 0 x) :
    oddError 2 x ≤ 4 ∧ nearError 2 x ≤ 4 := by
  obtain ⟨A,B,C,a,b,c,s⟩ := hx
  have := smallFactors a b
  unfold Sig at c
  have l : x < 64 := by omega
  have v : x=5 ∨ x=6 ∨ x=9 ∨ x=10 ∨ x=11 ∨ x=14 ∨ x=15 ∨ x=16 ∨ x=20 ∨ x=21 := by omega
  unfold oddError nearError shift
  rw [tinyLog l]
  rcases v with h|h|h|h|h|h|h|h|h|h <;> subst x <;> decide

private theorem tinyPos {x : Nat} (hx : Input 2 2 2 0 3 x) :
    oddError 2 x < 16 ∧
    (nearError 2 x = 0 ∨ nearError 2 x = 1 ∨ nearError 2 x = 2 ∨ nearError 2 x = 4) := by
  obtain ⟨A,B,C,a,b,c,s⟩ := hx
  have := smallFactors a b
  unfold Sig at c
  have l : x < 64 := by omega
  have v : x=7 ∨ x=10 ∨ x=12 ∨ x=15 ∨ x=18 ∨ x=20 ∨ x=22 ∨ x=25 ∨ x=28 ∨ x=30 ∨ x=33 := by omega
  unfold oddError nearError shift
  rw [tinyLog l]
  rcases v with h|h|h|h|h|h|h|h|h|h|h <;> subst x <;> decide


private theorem upToFour {r z : Nat} (hr : 2 ≤ r) (hz : z ≤ 4) : Word r z := by
  have hi := Nat.pow_le_pow_right (n:=2) (by decide) hr
  by_cases h : z = 4
  · exact ⟨1,2,by omega,by omega⟩
  exact fits (by omega)

/-- The two-bit corrections relative to the general table. -/
theorem twoBit {d e r : Nat} (al : d=0 ∨ e=0) :
    ((∀ x, Input 2 2 2 d e x → Word r (oddError 2 x)) ↔
      (if d=1 then 2 else oddWidth 2 d e) ≤ r) ∧
    ((∀ x, Input 2 2 2 d e x → Word r (nearError 2 x)) ↔
      (if e=3 then 1 else nearWidth 2 d e) ≤ r) := by
  have a : Sig 2 3 := by unfold Sig; decide
  by_cases l : d=1
  · have : e=0 := by omega
    subst d; subst e
    have hx : Input 2 2 2 1 0 21 := same (d:=1) (e:=0) a a a
    have h : oddError 2 21 = 3 ∧ nearError 2 21 = 3 := by
      unfold oddError nearError shift
      rw [tinyLog (by decide : 21 < 64)]
      decide
    change (_ ↔ 2 ≤ r) ∧ (_ ↔ 2 ≤ r)
    constructor <;> constructor
    · intro all
      have w := all 21 hx
      rw [h.1] at w
      exact wide (by decide) (by decide) w
    · exact fun hr _ hy => upToFour hr (tinyNeg hy).1
    · intro all
      have w := all 21 hx
      rw [h.2] at w
      exact wide (by decide) (by decide) w
    · exact fun hr _ hy => upToFour hr (tinyNeg hy).2
  by_cases b : e=3
  · have : d=0 := by omega
    subst d; subst e
    have hx : Input 2 2 2 0 3 33 := same (d:=0) (e:=3) a a a
    have h : oddError 2 33 = 15 ∧ nearError 2 33 = 1 := by
      unfold oddError nearError shift
      rw [tinyLog (by decide : 33 < 64)]
      decide
    change (_ ↔ 4 ≤ r) ∧ (_ ↔ 1 ≤ r)
    constructor <;> constructor
    · intro all
      have w := all 33 hx
      rw [h.1] at w
      exact wide (by decide) (by decide) w
    · intro hr y hy
      exact fits (Nat.lt_of_lt_of_le (tinyPos hy).1 (Nat.pow_le_pow_right (n:=2) (by decide) hr))
    · intro all
      have w := all 33 hx
      rw [h.2] at w
      exact wide (by decide) (by decide) w
    · intro hr y hy
      have t := Nat.pow_le_pow_right (n:=2) (by decide) hr
      rcases (tinyPos hy).2 with h|h|h|h
      · exact fits (by omega)
      · exact fits (by omega)
      · exact ⟨1,1,by omega,by omega⟩
      · exact ⟨1,2,by omega,by omega⟩
  rw [if_neg l, if_neg b]
  have row := tinyRows al l b
  have hg : 1 ≤ nearWidth 2 d e := by
    unfold nearWidth oddWidth
    repeat' first | split | omega
  exact ⟨⟨lower_odd (by decide) row, upper_odd (by decide) row⟩,
    ⟨lower_near (by decide) row, upper_near (by decide) hg row⟩⟩

#print axioms twoBit

end Residual
