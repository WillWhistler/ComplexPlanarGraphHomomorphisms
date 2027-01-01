module

public import SymPlGH.Paper.Section14PlusExprTokens
public import SymPlGH.Paper.Section14PlusDiscPrograms
public import SymPlGH.Evaluation.Odd.Record.Flatten

/-!
# A code of an expression of bounded size read off its word (Lemmas 14.36 and 14.37)

When a program prints the word of an expression (`Expr.plainToks`) and the word has length at most `H`, every choice
`i` of a finite set that is made from the expression, an element `ρ` of a finite set and a labelling of the expression
is computed in polynomial time from the input, the index of `ρ` and the code of the labelling (`Expr.encode`): the
word, the index and the code are cut to bounded lengths, and a finite table, fixed once, is read at the three.

* `truncNatP`: the index of a number below `m`, or nothing, as a program.
* `Expr.length_encode`, `Expr.arity_le_plainToks`: the code of a labelling has the length of the arity, at most twice
  the length of the word.
* `exists_codeP_of_plainToks`: **the program of the choices**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (NB)

attribute [local instance] Classical.propDecidable

/-! ## Numbers below a bound -/

section Trunc

variable (m : ℕ)

/-- The number below `m` at a number below `k`. -/
def truncNat (k x : ℕ) : Option (Fin m) := if x < k then (if h : x < m then some ⟨x, h⟩ else none) else none

/-- **The number below `m` at a number below `k`, as a program.** -/
def truncNatAux : (k : ℕ) → Program ℕ (Option (Fin m)) NB (finiteTypeBitEncoding (Option (Fin m)))
  | 0 => constant _ _ none
  | k + 1 => (selectByBool (finiteTypeBitEncoding (Option (Fin m)))).comp
      ((equal.comp ((Program.identity NB).fanout (constant NB NB k))).fanout
        ((constant NB _ (if h : k < m then some ⟨k, h⟩ else none)).fanout (truncNatAux k)))

theorem truncNatAux_run : ∀ (k x : ℕ), (truncNatAux m k).run x = truncNat m k x
  | 0, x => by simp [truncNatAux, truncNat, constant_run]
  | k + 1, x => by
      simp only [truncNatAux, Program.comp_run, Program.fanout_run, Program.identity_run, constant_run, equal_run,
        selectByBool_run, truncNatAux_run k x]
      by_cases hx : x = k
      · subst hx; simp [truncNat]
      · rw [if_neg (by simpa using hx)]
        unfold truncNat
        by_cases hk : x < k
        · rw [if_pos hk, if_pos (by omega)]
        · rw [if_neg hk, if_neg (by omega)]

/-- **The index of a number below `m`, or nothing, as a program.** -/
def truncNatP : Program ℕ (Option (Fin m)) NB (finiteTypeBitEncoding (Option (Fin m))) := truncNatAux m m

theorem truncNatP_run (x : ℕ) (hx : x < m) : (truncNatP m).run x = some ⟨x, hx⟩ := by
  rw [truncNatP, truncNatAux_run]
  simp [truncNat, hx]

end Trunc

/-! ## The length of the code of a labelling -/

namespace Expr

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ} {d : ℕ}

/-- The code of a labelling has the length of the arity. -/
theorem length_encode (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d) :
    ∀ {u v : List (Fin n)} (e : Expr S u v) (μ : Expr.Labels G readers e), (Expr.encode code hr e μ).length = e.arity
  | _, _, .coupon _, _ => rfl
  | _, _, .id _, _ => rfl
  | _, _, .read _, _ => rfl
  | _, _, .comp f g, μ => by
      simp only [Expr.encode, List.length_cons, List.length_append, length_encode code hr f, length_encode code hr g,
        Expr.arity]
      omega
  | _, _, .tensor f g, μ => by
      simp only [Expr.encode, List.length_cons, List.length_append, length_encode code hr f, length_encode code hr g,
        Expr.arity]
      omega

/-- The arity is at most twice the length of the word. -/
theorem arity_le_plainToks : ∀ {u v : List (Fin n)} (e : Expr S u v), e.arity ≤ 2 * e.plainToks.length
  | _, _, .coupon _ => by simp [Expr.arity, Expr.plainToks]
  | _, _, .id _ => by simp [Expr.arity, Expr.plainToks]; omega
  | _, _, .read _ => by simp [Expr.arity, Expr.plainToks]
  | _, _, .comp f g => by
      have := arity_le_plainToks f
      have := arity_le_plainToks g
      simp only [Expr.arity, Expr.plainToks, List.length_cons, List.length_append]
      omega
  | _, _, .tensor f g => by
      have := arity_le_plainToks f
      have := arity_le_plainToks g
      simp only [Expr.arity, Expr.plainToks, List.length_cons, List.length_append]
      omega

end Expr

/-! ## The program of the choices -/

section Choices

variable {A : Type} (eA : BitEncoding A) {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ} {d : ℕ}
  (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d) (Rho : Type) [Fintype Rho] (N H nb : ℕ)
  (Good : ∀ {u v : List (Fin n)} (e : Expr S u v), Rho → Expr.Labels G readers e → Fin nb → Prop)

/-- **The table of the choices** at a cut word, index and code: a choice good at every expression with that word and
ports of length at most `N`, at the element of the index and the labelling of the code. -/
def choiceTable (k : Option (BoundedList (PlainTok n S.coupons) H) × (Option (Fin (Fintype.card Rho)) ×
    Option (BoundedList (Fin d) (2 * H)))) : ℕ :=
  match k with
  | (some t, some j, some c) =>
      if h : ∃ i : Fin nb, ∀ (s : Σ u v, Expr S u v) (μ : Expr.Labels G readers s.2.2),
          s.2.2.plainToks = t.1 → Expr.decode code s.2.2 c.1 = some (μ, []) → s.1.length ≤ N → s.2.1.length ≤ N →
            Good s.2.2 ((Fintype.equivFin Rho).symm j) μ i then (h.choose : ℕ) else 0
  | _ => 0

/-- **The program of the choices**: when a program prints the word of an expression of length at most `H` with ports
of length at most `N`, and every such expression has a good choice at every element and labelling, one program
computes a good choice from the input, the index of the element and the code of the labelling. -/
theorem exists_codeP_of_plainToks
    (hgood : ∀ {u v : List (Fin n)} (e : Expr S u v) (ρ : Rho) (μ : Expr.Labels G readers e),
      u.length ≤ N → v.length ≤ N → ∃ i, Good e ρ μ i)
    (lamP : Program A (List (PlainTok n S.coupons)) eA (plainToksBits n S.coupons)) :
    ∃ P : Program (A × (ℕ × List (Fin d))) ℕ
        (prodBitEncoding eA (prodBitEncoding NB (listBitEncoding (finBitEncoding d)))) NB,
      ∀ (a : A) {u v : List (Fin n)} (e : Expr S u v), lamP.run a = e.plainToks → e.plainToks.length ≤ H →
        u.length ≤ N → v.length ≤ N → ∀ (ρ : Rho) (μ : Expr.Labels G readers e),
          ∃ h : P.run (a, ((Fintype.equivFin Rho ρ : ℕ), Expr.encode code hr e μ)) < nb, Good e ρ μ ⟨_, h⟩ := by
  let tokE := finiteTypeBitEncoding (PlainTok n S.coupons)
  let I := prodBitEncoding eA (prodBitEncoding NB (listBitEncoding (finBitEncoding d)))
  let tP : Program (A × (ℕ × List (Fin d))) _ I (boundedBits H) :=
    (boundedCodeP H tokE).comp (lamP.comp (projectFirst eA _))
  let rP : Program (A × (ℕ × List (Fin d))) _ I (finiteTypeBitEncoding (Option (Fin (Fintype.card Rho)))) :=
    (truncNatP (Fintype.card Rho)).comp ((projectFirst NB _).comp (projectSecond eA _))
  let cP : Program (A × (ℕ × List (Fin d))) _ I (boundedBits (2 * H)) :=
    (boundedCodeP (2 * H) (finBitEncoding d)).comp ((projectSecond NB _).comp (projectSecond eA _))
  refine ⟨(ofFiniteDomain (prodBitEncoding (boundedBits H) (prodBitEncoding
      (finiteTypeBitEncoding (Option (Fin (Fintype.card Rho)))) (boundedBits (2 * H)))) NB
      (choiceTable code Rho N H nb Good)).comp (tP.fanout (rP.fanout cP)), ?_⟩
  intro a u v e hlam hH hu hv ρ μ
  have hlen : (Expr.encode code hr e μ).length ≤ 2 * H := by
    rw [Expr.length_encode]
    exact (Expr.arity_le_plainToks e).trans (Nat.mul_le_mul_left 2 hH)
  have hrun : ((ofFiniteDomain (prodBitEncoding (boundedBits H) (prodBitEncoding
      (finiteTypeBitEncoding (Option (Fin (Fintype.card Rho)))) (boundedBits (2 * H)))) NB
      (choiceTable code Rho N H nb Good)).comp (tP.fanout (rP.fanout cP))).run
        (a, ((Fintype.equivFin Rho ρ : ℕ), Expr.encode code hr e μ)) =
      choiceTable code Rho N H nb Good (some ⟨e.plainToks, hH⟩, some (Fintype.equivFin Rho ρ),
        some ⟨Expr.encode code hr e μ, hlen⟩) := by
    simp only [tP, rP, cP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
      boundedCodeP_run, ofFiniteDomain_run, hlam, truncNatP_run _ _ (Fintype.equivFin Rho ρ).isLt, boundedCode, hH,
      hlen, dite_true]
  have hex : ∃ i : Fin nb, ∀ (s : Σ u v, Expr S u v) (μ' : Expr.Labels G readers s.2.2),
      s.2.2.plainToks = e.plainToks → Expr.decode code s.2.2 (Expr.encode code hr e μ) = some (μ', []) →
        s.1.length ≤ N → s.2.1.length ≤ N →
          Good s.2.2 ((Fintype.equivFin Rho).symm (Fintype.equivFin Rho ρ)) μ' i := by
    obtain ⟨i, hi⟩ := hgood e ρ μ hu hv
    refine ⟨i, fun s μ' hs hdec _ _ => ?_⟩
    obtain ⟨u', v', e'⟩ := s
    have hse := Expr.plainToks_injective e' e hs
    cases hse
    have hd := Expr.decode_encode code hr e μ []
    rw [List.append_nil] at hd
    rw [hd] at hdec
    simp only [Option.some.injEq, Prod.mk.injEq, and_true] at hdec
    subst hdec
    simpa using hi
  have hval : choiceTable code Rho N H nb Good (some ⟨e.plainToks, hH⟩, some (Fintype.equivFin Rho ρ),
      some ⟨Expr.encode code hr e μ, hlen⟩) = (hex.choose : ℕ) := by
    simp only [choiceTable]
    rw [dite_cond_eq_true (eq_true hex)]
  rw [hrun, hval]
  refine ⟨hex.choose.isLt, ?_⟩
  have hd := Expr.decode_encode code hr e μ []
  rw [List.append_nil] at hd
  have := hex.choose_spec ⟨u, v, e⟩ μ rfl hd hu hv
  simpa using this

end Choices

/-! ## The program of the choices from a key -/

section Keys

variable {A : Type} (eA : BitEncoding A) {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ} {d : ℕ}
  (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d) (Rho : Type) [Fintype Rho] (N H nb : ℕ)
  (Good : ∀ {u v : List (Fin n)} (e : Expr S u v), Rho → Expr.Labels G readers e → Fin nb → Prop)
  {κ : Type} [Fintype κ] [DecidableEq κ] (dec : List κ → Option (Σ u v, Expr S u v))

/-- **The table of the choices at a key**: a choice good at the expression that the cut key names, with ports of length
at most `N`, at the element of the index and the labelling of the code. -/
def keyChoiceTable (k : Option (BoundedList κ H) × (Option (Fin (Fintype.card Rho)) ×
    Option (BoundedList (Fin d) H))) : ℕ :=
  match k with
  | (some t, some j, some c) =>
      if h : ∃ i : Fin nb, ∀ (s : Σ u v, Expr S u v) (μ : Expr.Labels G readers s.2.2),
          dec t.1 = some s → Expr.decode code s.2.2 c.1 = some (μ, []) → s.1.length ≤ N → s.2.1.length ≤ N →
            Good s.2.2 ((Fintype.equivFin Rho).symm j) μ i then (h.choose : ℕ) else 0
  | _ => 0

/-- **The program of the choices from a key**: when a program prints a key, a word of length at most `H` over a finite
alphabet that names an expression of arity at most `H` with ports of length at most `N`, and every such expression has
a good choice at every element and labelling, one program computes a good choice from the input, the index of the
element and the code of the labelling. -/
theorem exists_codeP_of_key
    (hgood : ∀ {u v : List (Fin n)} (e : Expr S u v) (ρ : Rho) (μ : Expr.Labels G readers e),
      u.length ≤ N → v.length ≤ N → ∃ i, Good e ρ μ i)
    (keyP : Program A (List κ) eA (listBitEncoding (finiteTypeBitEncoding κ))) :
    ∃ P : Program (A × (ℕ × List (Fin d))) ℕ
        (prodBitEncoding eA (prodBitEncoding NB (listBitEncoding (finBitEncoding d)))) NB,
      ∀ (a : A) {u v : List (Fin n)} (e : Expr S u v), dec (keyP.run a) = some ⟨u, v, e⟩ →
        (keyP.run a).length ≤ H → e.arity ≤ H → u.length ≤ N → v.length ≤ N →
          ∀ (ρ : Rho) (μ : Expr.Labels G readers e),
            ∃ h : P.run (a, ((Fintype.equivFin Rho ρ : ℕ), Expr.encode code hr e μ)) < nb, Good e ρ μ ⟨_, h⟩ := by
  let kE := finiteTypeBitEncoding κ
  let I := prodBitEncoding eA (prodBitEncoding NB (listBitEncoding (finBitEncoding d)))
  let tP : Program (A × (ℕ × List (Fin d))) _ I (boundedBits H) :=
    (boundedCodeP H kE).comp (keyP.comp (projectFirst eA _))
  let rP : Program (A × (ℕ × List (Fin d))) _ I (finiteTypeBitEncoding (Option (Fin (Fintype.card Rho)))) :=
    (truncNatP (Fintype.card Rho)).comp ((projectFirst NB _).comp (projectSecond eA _))
  let cP : Program (A × (ℕ × List (Fin d))) _ I (boundedBits H) :=
    (boundedCodeP H (finBitEncoding d)).comp ((projectSecond NB _).comp (projectSecond eA _))
  refine ⟨(ofFiniteDomain (prodBitEncoding (boundedBits H) (prodBitEncoding
      (finiteTypeBitEncoding (Option (Fin (Fintype.card Rho)))) (boundedBits H))) NB
      (keyChoiceTable code Rho N H nb Good dec)).comp (tP.fanout (rP.fanout cP)), ?_⟩
  intro a u v e hdec hH har hu hv ρ μ
  have hlen : (Expr.encode code hr e μ).length ≤ H := by
    rw [Expr.length_encode]
    exact har
  have hrun : ((ofFiniteDomain (prodBitEncoding (boundedBits H) (prodBitEncoding
      (finiteTypeBitEncoding (Option (Fin (Fintype.card Rho)))) (boundedBits H))) NB
      (keyChoiceTable code Rho N H nb Good dec)).comp (tP.fanout (rP.fanout cP))).run
        (a, ((Fintype.equivFin Rho ρ : ℕ), Expr.encode code hr e μ)) =
      keyChoiceTable code Rho N H nb Good dec (some ⟨keyP.run a, hH⟩, some (Fintype.equivFin Rho ρ),
        some ⟨Expr.encode code hr e μ, hlen⟩) := by
    simp only [tP, rP, cP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
      boundedCodeP_run, ofFiniteDomain_run, truncNatP_run _ _ (Fintype.equivFin Rho ρ).isLt, boundedCode, hH,
      hlen, dite_true]
  have hd := Expr.decode_encode code hr e μ []
  rw [List.append_nil] at hd
  have hex : ∃ i : Fin nb, ∀ (s : Σ u v, Expr S u v) (μ' : Expr.Labels G readers s.2.2),
      dec (keyP.run a) = some s → Expr.decode code s.2.2 (Expr.encode code hr e μ) = some (μ', []) →
        s.1.length ≤ N → s.2.1.length ≤ N →
          Good s.2.2 ((Fintype.equivFin Rho).symm (Fintype.equivFin Rho ρ)) μ' i := by
    obtain ⟨i, hi⟩ := hgood e ρ μ hu hv
    refine ⟨i, fun s μ' hs hdec' _ _ => ?_⟩
    rw [hdec] at hs
    cases (Option.some.inj hs)
    rw [hd] at hdec'
    simp only [Option.some.injEq, Prod.mk.injEq, and_true] at hdec'
    subst hdec'
    simpa using hi
  have hval : keyChoiceTable code Rho N H nb Good dec (some ⟨keyP.run a, hH⟩, some (Fintype.equivFin Rho ρ),
      some ⟨Expr.encode code hr e μ, hlen⟩) = (hex.choose : ℕ) := by
    simp only [keyChoiceTable]
    rw [dite_cond_eq_true (eq_true hex)]
  rw [hrun, hval]
  refine ⟨hex.choose.isLt, ?_⟩
  have := hex.choose_spec ⟨u, v, e⟩ μ hdec hd hu hv
  simpa using this

end Keys

end SymPlGH.Paper.Section14Record
