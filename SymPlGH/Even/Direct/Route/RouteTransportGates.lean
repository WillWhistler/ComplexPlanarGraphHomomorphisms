module

public import SymPlGH.Even.Direct.TransportGateRange
public import SymPlGH.Even.Direct.RouteStrip.RouteStripPieces
public import SymPlGH.Even.Direct.Route.RouteMemoHandle
public import SymPlGH.Even.Direct.Even.EvenTransportCoupon
public import SymPlGH.Even.Direct.Even.EvenTransportSel

@[expose] public section

attribute [local simp] Function.swap

/-!
# The range and the kill of the transport gates at the typed datum of the route

Lemma 14.37: the local crossing is unitary between these spaces on the selected lines (the
gate by Lemmas 14.24 and 14.34, the passage of the reference by Lemma 13.27). So the column of the
node is a unitary image of the column of the child tensored with a nonzero map;
Lemma 14.37 (the gate of a transport at a letter: the cup of the dual letter beside the current, then the transport of
the current through the letter), Section 14 (the restriction `β_(X,M) : X ⊗ M → N ⊗ X` is an
actual unitary), Lemmas 14.24 and 14.34 (natural gates; the travelling letter keeps its position through a
transport), Lemmas 13.19 and 14.23; Lemma 14.24.

A coupon of the table whose matrix passes the reference has the value `I ⊗ B` at the unit, retyped along its words
(`unitOf_castCoupon_of_passes`). A transport coupon `a b → d a` of a datum, natural for every code, whose complex matrix
has the code form of the reader square of its travelling letter (`LetterCode`) and is a coisometry, is natural, carries
the reader of its letter at every slot (`squareProp_castCoupon_swap` with `letterSquare_datum`) and has a right inverse
`I ⊗ conj(B)ᵀ` (`EvenDatumCore.transportCoupon_laws`). The code facts move along equal coupons and letters
(`EvenDatumCore.letterCode_transport_congr`, `EvenDatumCore.transportMatrix_coisometry_congr`).

At the route the gate of the transport of a state through a typed letter is `trGate` on the transports of the states
(`stateTpT`) and the genuine cups of the duals of the typed letters (`stateCupG`). The cup is the cup coupon of the far
letter (`sigma_stateCupG`), so the readers of its word at two different slots kill it (`killProp_stateCupG`,
Lemma 14.23) and those at one slot factor through it when the far and dual letters are lines and the far letter meets
every block on the left (`factorProp_stateCupG`, Lemma 13.19). The letter transport at a state of a
typed letter whose untyped letter is the
canonical letter of a letter of the class `TQ` is the coupon of that letter (`stateTpIdx`), so it has the laws above
when the coupons of the class at every state do (`stateTp_laws`). Hence the range condition of Lemma 14.37 at the
transport gates of the route (`routeTrGate_hB`): at a typed letter of the class, at every state, a probe row supported
on the selected words with the far letter at `fi` and the dual letter at `di` and killed by the local matrix of the gate
is zero when `fi = di`, and every such row is killed when `fi ≠ di`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker Matrix

/-! ## A coupon passing the reference -/

section Coupon

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The value at the unit of a coupon passing the reference, retyped along its words** (Lemma 13.19): `I ⊗ B` at every
consistent label. -/
theorem unitOf_castCoupon_of_passes (laws : R.Laws) (k : Fin R.signature.coupons) {u v : List (Fin R.letters)}
    (hin : R.signature.input k = u) (hout : R.signature.output k = v)
    (B : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K) (hB : HEq (R.signatureMat k) B)
    (hpass : PassesReference u v B)
    (ℓ : Expr.Labels R.Perms R.readerCount
      (castTarget hout (castSource hin (SymPlGH.Evaluation.Odd.Record.Expr.coupon k))))
    (hc : R.ConsistentNode laws (castTarget hout (castSource hin (SymPlGH.Evaluation.Odd.Record.Expr.coupon k))) ℓ) :
    R.unitOf laws (castTarget hout (castSource hin (SymPlGH.Evaluation.Odd.Record.Expr.coupon k))) ℓ =
      (1 : Matrix R.Reg R.Reg L.K) ⊗ₖ B := by
  obtain ⟨g₀, hU, hc₀⟩ := unitOf_couponCast laws k hout hin ℓ
  have hnat : R.NaturalCoupon laws k :=
    naturalCoupon_of_passes laws k (passesReference_of_heq hin.symm hout.symm B (R.signatureMat k) hB.symm hpass)
  refine eq_of_heq (hU.trans ?_)
  rw [unitOf_coupon_natural laws k hnat g₀ (hc₀ hc)]
  subst hin hout
  obtain rfl := eq_of_heq hB
  rw [conjugate_eq_of_passes laws hpass]

/-- **A coupon passing the reference whose matrix has a right inverse has a right inverse at the unit**, retyped along
its words: `(I ⊗ B)(I ⊗ W) = I ⊗ BW`. -/
theorem rightInvProp_castCoupon_of_passes (laws : R.Laws) (k : Fin R.signature.coupons) {u v : List (Fin R.letters)}
    (hin : R.signature.input k = u) (hout : R.signature.output k = v)
    (B : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K) (hB : HEq (R.signatureMat k) B)
    (hpass : PassesReference u v B) (W : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim v) L.K)
    (hW : B * W = 1) :
    RightInvProp R laws _ _ (castTarget hout (castSource hin (SymPlGH.Evaluation.Odd.Record.Expr.coupon k))) := by
  intro ℓ hc
  refine ⟨(1 : Matrix R.Reg R.Reg L.K) ⊗ₖ W, ?_⟩
  rw [unitOf_castCoupon_of_passes laws k hin hout B hB hpass ℓ hc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hW,
    Matrix.one_kronecker_one]

end Coupon

section Conj

/-- **A coisometry read through a star embedding has the conjugate transpose as a right inverse**: when the complex
matrix `B.map e` satisfies `(B.map e)(B.map e)ᴴ = 1` and the conjugation of the field is the complex one,
`B · conj(B)ᵀ = 1`, the embedding being injective. -/
theorem mul_transpose_map_conj_eq_one {X Y K : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Field K]
    (e : K →+* ℂ) (conj : K →+* K) (hc : ∀ x, e (conj x) = starRingEnd ℂ (e x)) (B : Matrix X Y K)
    (hU : B.map e * (B.map e)ᴴ = 1) : B * B.transpose.map conj = 1 := by
  apply Matrix.map_injective e.injective
  show (B * B.transpose.map conj).map e = (1 : Matrix X X K).map e
  rw [Matrix.map_mul, Matrix.map_one _ (map_zero e) (map_one e)]
  convert hU using 2
  ext i j
  simp [hc]

end Conj

/-! ## The laws of a transport coupon from its code facts -/

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  {C : EvenDatumCore K' e names dimOf} {L : ExactFieldPresentation} {f : ℂ → L.K} {conj : L.K →+* L.K}

/-- **The code form of the reader square of a transport moves along equal coupons and letters.** -/
theorem letterCode_transport_congr {k k' : Fin C.coupons} {a b d a' b' d' : Fin (2 * names.length)} (hk : k = k')
    (ha : a = a') (hb : b = b') (hd : d = d')
    (h : ∀ (hin : (C.couponWords k).1.map C.lo = [a, b]) (hout : (C.couponWords k).2.map C.lo = [d, a]),
      C.LetterCode a b d (C.transportMatrix k hin hout))
    (hin' : (C.couponWords k').1.map C.lo = [a', b']) (hout' : (C.couponWords k').2.map C.lo = [d', a']) :
    C.LetterCode a' b' d' (C.transportMatrix k' hin' hout') := by
  subst hk ha hb hd
  exact h hin' hout'

/-- **A transport matrix that is a coisometry stays one along equal coupons and letters.** -/
theorem transportMatrix_coisometry_congr {k k' : Fin C.coupons} {a b d a' b' d' : Fin (2 * names.length)}
    (hk : k = k') (ha : a = a') (hb : b = b') (hd : d = d')
    (h : ∀ (hin : (C.couponWords k).1.map C.lo = [a, b]) (hout : (C.couponWords k).2.map C.lo = [d, a]),
      C.transportMatrix k hin hout * (C.transportMatrix k hin hout)ᴴ = 1)
    (hin' : (C.couponWords k').1.map C.lo = [a', b']) (hout' : (C.couponWords k').2.map C.lo = [d', a']) :
    C.transportMatrix k' hin' hout' * (C.transportMatrix k' hin' hout')ᴴ = 1 := by
  subst hk ha hb hd
  exact h hin' hout'

/-- **The laws of a transport coupon of the table from its code facts** (Section 14 and
Lemmas 14.24 and 14.34): a coupon
with
datum words `a b → d a`, natural for every code, whose complex matrix has the code form of the reader square of the
travelling letter and is a coisometry, is natural, its value retyped along the words carries the reader of the letter
at every slot from the first input letter to the last output letter, and has a right inverse, `I ⊗ conj(B)ᵀ` (the
complex embedding is injective and the conjugation of the field is the complex one). -/
theorem transportCoupon_laws (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))
    (laws : (C.datum f conj).Laws) (k : Fin C.coupons) {a b d : Fin (2 * names.length)}
    (hin : (C.couponWords k).1.map C.lo = [a, b]) (hout : (C.couponWords k).2.map C.lo = [d, a])
    (nat : C.CodeNatural k) (hL : C.LetterCode a b d (C.transportMatrix k hin hout))
    (hU : C.transportMatrix k hin hout * (C.transportMatrix k hin hout)ᴴ = 1) :
    (C.datum f conj).NaturalCoupon laws (C.tableCoupon f conj k) ∧
      (∀ n : ℕ, SquareProp (C.datum f conj) laws (optPos [some n, none]) (optPos [none, some n]) _ _
        (castTarget ((C.tableCoupon_output k).trans hout) (castSource ((C.tableCoupon_input k).trans hin)
          (SymPlGH.Evaluation.Odd.Record.Expr.coupon (C.tableCoupon f conj k))))) ∧
      RightInvProp (C.datum f conj) laws _ _
        (castTarget ((C.tableCoupon_output k).trans hout) (castSource ((C.tableCoupon_input k).trans hin)
          (SymPlGH.Evaluation.Odd.Record.Expr.coupon (C.tableCoupon f conj k)))) := by
  set BC := C.transportMatrix k hin hout with hBC
  have hBCh : HEq (C.couponMatrixC k) BC := C.transportMatrix_heq k hin hout
  set B : Matrix (WordIdx (C.datum f conj).letterDim [d, a]) (WordIdx (C.datum f conj).letterDim [a, b]) L.K :=
    BC.map f with hB
  have hk : (C.tableCoupon f conj k).val < (C.datum f conj).coupons := k.2
  have hmat : HEq ((C.datum f conj).signatureMat (C.tableCoupon f conj k)) B :=
    ((C.datum f conj).signatureMat_heq_coupon _ hk).trans
      (heq_map_of_heq (dim := C.dim) f hin hout (C.couponMatrixC k) BC hBCh)
  have hpass : PassesReference (R := C.datum f conj) [a, b] [d, a] B :=
    passesReference_of_heq (R := C.datum f conj) hin hout ((C.datum f conj).coupon k) B
      (heq_map_of_heq (dim := C.dim) f hin hout (C.couponMatrixC k) BC hBCh)
      (C.passesReference_tableCoupon hf k nat)
  have hBmap : B.map L.complexEmbedding = BC := by
    ext o i
    obtain ⟨o', i', e'⟩ := entries_of_heq hin hout (C.couponMatrixC k) BC hBCh o i
    change L.complexEmbedding (f (BC o i)) = BC o i
    rw [e']
    exact hf _ (C.complexData.coupon_mem k o' i')
  have hU' : B.map L.complexEmbedding * (B.map L.complexEmbedding)ᴴ = 1 := by
    rw [hBmap]
    exact hU
  exact ⟨C.naturalCoupon_tableCoupon hf laws k nat, fun n => squareProp_castCoupon_swap laws _ _ _ B hmat hpass
    (letterSquare_datum hf hc laws a b d B (by rw [hBmap]; exact hL)) n,
    rightInvProp_castCoupon_of_passes laws _ _ _ B hmat hpass _
      (mul_transpose_map_conj_eq_one L.complexEmbedding conj hc B hU')⟩

end EvenDatumCore

/-! ## The cups and the transports of the states -/

section States

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  {C₀ : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C₀)
  (s : Letter → Equiv.Perm V) (hTC : TypedCouponsOf TD s C₀) (f : ℂ → L.K) (conj : L.K →+* L.K)
  (cur : ℕ → Prop) (m₀ : ℕ)

/-- **The coupon index of the letter transport at a state**: the typed coupon of the untyped transport of the current
of the state at its lift. -/
def stateTpIdx (x : Letter) (M : ℕ) : Fin TD.coupons :=
  hTC.num (.inl (H.transIdx x (stateCur cur m₀ M), stateLift V M))

variable {cur m₀}

/-- The index of the letter transport at a state of a canonical letter is that of the letter. -/
theorem stateTpIdx_canon (x : Letter) (M : ℕ) :
    stateTpIdx TD H s hTC cur m₀ (canonLetter κ.names x) M = stateTpIdx TD H s hTC cur m₀ x M := by
  simp only [stateTpIdx, RouteCoupons.transIdx, canonLetter_idem C₀.names_pos]

variable (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)

/-- **The cup of the gate of a typed letter at a state is the cup coupon of its far letter** (Lemmas 14.24 and 14.37),
with its words: the far letter is the dual of the typed letter of the letter before the state. -/
theorem sigma_stateCupG (M : ℕ) (y : Letter) :
    (⟨_, _, stateCupG TD s f conj (cur := cur) (m₀ := m₀) mate M y⟩ : Σ u v, OExpr (TD.datum f conj).signature u v) =
      ⟨_, _, datumCupE (TD.datum f conj) (TD.lo (dualLetter (stateLetT κ s M y)))⟩ := by
  unfold stateCupG cupAtCur letterCupOf datumCupE
  exact ((sigma_castTarget _ _).trans ((sigma_castTarget _ _).trans (sigma_castSource _ _))).trans
    ((sigma_castTarget _ _).trans (sigma_castSource _ _)).symm

variable (hfT : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x)) (laws : (TD.datum f conj).Laws)

include hfT hc in
/-- **The readers of the cup word of a gate at two different slots kill the cup** (Lemmas 13.19 and 14.23). -/
theorem killProp_stateCupG (M : ℕ) (y : Letter) (i j : ℕ) (hij : i ≠ j) :
    KillProp (TD.datum f conj) laws (optPos [some i, some j]) _ _
      (stateCupG TD s f conj (cur := cur) (m₀ := m₀) mate M y) :=
  transfer_sigma (KillProp (TD.datum f conj) laws (optPos [some i, some j]))
    (sigma_stateCupG TD s f conj mate M y).symm (killProp_datumCupE TD hfT hc laws _ i j hij)

include hfT hc in
/-- **The readers of the cup word of a gate at one slot factor through the cup** (Lemmas 13.19 and 14.37): when the far
letter and the dual letter are lines and the far letter meets every block on the left at every slot. -/
theorem factorProp_stateCupG {M : MoritaLines (TD.datum f conj) laws} {hsize : ∀ c, 0 < M.size c}
    (ML : MultLines M hsize) (Q : ℕ) (y : Letter)
    (hfar : M.isLine (stateLoT TD s (stateTrT κ s cur m₀ y Q) (dualLetter y))) (hdual : M.isLine (stateLoT TD s Q y))
    (hrow : ∀ (i : Fin ((TD.datum f conj).readerCount (stateLoT TD s (stateTrT κ s cur m₀ y Q) (dualLetter y))))
      (c : Fin M.blocks), ∃ c', 0 < M.mult (stateLoT TD s (stateTrT κ s cur m₀ y Q) (dualLetter y)) i c c')
    (n : ℕ) :
    FactorProp (TD.datum f conj) laws (optPos [some n, some n]) _ _
      (stateCupG TD s f conj (cur := cur) (m₀ := m₀) mate Q y) := by
  have hF := stateLoT_far TD s (cur := cur) (m₀ := m₀) mate Q y
  rw [hF] at hfar hrow
  have hd : (TD.datum f conj).dual (TD.lo (dualLetter (stateLetT κ s Q y))) = stateLoT TD s Q y := by
    rw [← TD.lo_dual_datum (f := f) (conj := conj), dualLetter_dualLetter, stateLoT_eq]
  exact transfer_sigma (FactorProp (TD.datum f conj) laws (optPos [some n, some n]))
    (sigma_stateCupG TD s f conj mate Q y).symm
    (factorProp_datumCupE TD hfT hc laws ML _ hfar (by rw [hd]; exact hdual) hrow n)

variable (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1)
  (hct : ∀ x m, cur m → cur (routeTr κ x m)) (hm₀ : cur m₀)

include hfT hc hcs hct hm₀ in
/-- **The laws of the letter transport at a state of a typed letter of the class** (Section 14 and
Lemmas 14.24 and 14.34):
when the untyped letter of `y` is the canonical letter of a letter `x` of `TQ`, the letter transport at every
state is that of `x`, so, the transports of the letters of `TQ` at every state being natural for every code with the
code form of the reader square of their letter and a coisometry for their complex matrices, it is natural, carries the
reader of its letter at every slot and has a right inverse. -/
theorem stateTp_laws (TQ : Letter → Prop)
    (natT : ∀ x, TQ x → ∀ M, TD.CodeNatural (stateTpIdx TD H s hTC cur m₀ x M))
    (codeT : ∀ x, TQ x → ∀ M
      (hin : (TD.couponWords (stateTpIdx TD H s hTC cur m₀ x M)).1.map TD.lo =
        [stateLo TD s M x, stateCl TD s cur m₀ M])
      (hout : (TD.couponWords (stateTpIdx TD H s hTC cur m₀ x M)).2.map TD.lo =
        [stateCl TD s cur m₀ (stateTr κ s cur m₀ x M), stateLo TD s M x]),
      TD.LetterCode (stateLo TD s M x) (stateCl TD s cur m₀ M) (stateCl TD s cur m₀ (stateTr κ s cur m₀ x M))
        (TD.transportMatrix (stateTpIdx TD H s hTC cur m₀ x M) hin hout))
    (unitT : ∀ x, TQ x → ∀ M
      (hin : (TD.couponWords (stateTpIdx TD H s hTC cur m₀ x M)).1.map TD.lo =
        [stateLo TD s M x, stateCl TD s cur m₀ M])
      (hout : (TD.couponWords (stateTpIdx TD H s hTC cur m₀ x M)).2.map TD.lo =
        [stateCl TD s cur m₀ (stateTr κ s cur m₀ x M), stateLo TD s M x]),
      TD.transportMatrix (stateTpIdx TD H s hTC cur m₀ x M) hin hout *
        (TD.transportMatrix (stateTpIdx TD H s hTC cur m₀ x M) hin hout)ᴴ = 1)
    (y : Letter) (hy : ∃ x, TQ x ∧ untypeL y = canonLetter κ.names x) (M : ℕ) :
    (TD.datum f conj).NaturalCoupon laws (stateTpT TD H s hTC f conj cur m₀ y M) ∧
      (∀ n : ℕ, SquareProp (TD.datum f conj) laws (optPos [some n, none]) (optPos [none, some n]) _ _
        (transportLeafS (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
          (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀) y M)) ∧
      RightInvProp (TD.datum f conj) laws _ _
        (transportLeafS (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
          (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀) y M) := by
  obtain ⟨x, hx, hxy⟩ := hy
  have hk : stateTpIdx TD H s hTC cur m₀ x M = stateTpIdx TD H s hTC cur m₀ (untypeL y) M := by
    rw [hxy, stateTpIdx_canon]
  have ha : stateLo TD s M x = stateLoT TD s M y := by
    rw [stateLoT, hxy, stateLo_canon TD s C₀.names_pos]
  have hd : stateCl TD s cur m₀ (stateTr κ s cur m₀ x M) = stateCl TD s cur m₀ (stateTrT κ s cur m₀ y M) := by
    rw [stateTrT, hxy, stateTr_canon κ s cur m₀ C₀.names_pos]
  have hin : (TD.couponWords (stateTpIdx TD H s hTC cur m₀ (untypeL y) M)).1.map TD.lo =
      [stateLoT TD s M y, stateCl TD s cur m₀ M] :=
    (TD.tableCoupon_input (f := f) (conj := conj) _).symm.trans (stateTpT_input TD H s hTC f conj hcs hm₀ y M)
  have hout : (TD.couponWords (stateTpIdx TD H s hTC cur m₀ (untypeL y) M)).2.map TD.lo =
      [stateCl TD s cur m₀ (stateTrT κ s cur m₀ y M), stateLoT TD s M y] :=
    (TD.tableCoupon_output (f := f) (conj := conj) _).symm.trans (stateTpT_output TD H s hTC f conj hcs hct hm₀ y M)
  exact TD.transportCoupon_laws hfT hc laws _ hin hout (hk ▸ natT x hx M)
    (TD.letterCode_transport_congr hk ha rfl hd (codeT x hx M) hin hout)
    (TD.transportMatrix_coisometry_congr hk ha rfl hd (unitT x hx M) hin hout)

/-! ## The range condition at the transport gates of the route -/

include hfT hc hcs hct hm₀ in
/-- **The range condition of Lemma 14.37 at the transport gates of the typed datum of the route**, the hypothesis of the
rule of the nested word subdivisions with letters read at the port at the bent transport of a state through a typed
word (far letter `yᵛ` at the state after the letter, dual letter `y` at the state before it, the child of top label
`1`, the diagonal the equality of the far and dual slots): at a typed letter whose untyped letter is the canonical
letter of a letter of the class `TQ`, at every state, a probe row supported on the selected words with the far letter at
`fi` and the dual letter at `di` and killed by the local matrix of the gate at any twist is zero when `fi = di`, and
every such row is killed when `fi ≠ di`. The letter transports of the letters of `TQ` at every state are natural for
every code, with the code form of the reader square of their letter, and their complex matrices are coisometries
(Section 14); the far and dual letters are lines and the far letter meets every block on the left. -/
theorem routeTrGate_hB {M : MoritaLines (TD.datum f conj) laws} {hsize : ∀ c, 0 < M.size c}
    (ML : MultLines M hsize) (TQ : Letter → Prop)
    (natT : ∀ x, TQ x → ∀ M, TD.CodeNatural (stateTpIdx TD H s hTC cur m₀ x M))
    (codeT : ∀ x, TQ x → ∀ M
      (hin : (TD.couponWords (stateTpIdx TD H s hTC cur m₀ x M)).1.map TD.lo =
        [stateLo TD s M x, stateCl TD s cur m₀ M])
      (hout : (TD.couponWords (stateTpIdx TD H s hTC cur m₀ x M)).2.map TD.lo =
        [stateCl TD s cur m₀ (stateTr κ s cur m₀ x M), stateLo TD s M x]),
      TD.LetterCode (stateLo TD s M x) (stateCl TD s cur m₀ M) (stateCl TD s cur m₀ (stateTr κ s cur m₀ x M))
        (TD.transportMatrix (stateTpIdx TD H s hTC cur m₀ x M) hin hout))
    (unitT : ∀ x, TQ x → ∀ M
      (hin : (TD.couponWords (stateTpIdx TD H s hTC cur m₀ x M)).1.map TD.lo =
        [stateLo TD s M x, stateCl TD s cur m₀ M])
      (hout : (TD.couponWords (stateTpIdx TD H s hTC cur m₀ x M)).2.map TD.lo =
        [stateCl TD s cur m₀ (stateTr κ s cur m₀ x M), stateLo TD s M x]),
      TD.transportMatrix (stateTpIdx TD H s hTC cur m₀ x M) hin hout *
        (TD.transportMatrix (stateTpIdx TD H s hTC cur m₀ x M) hin hout)ᴴ = 1)
    (hfar : ∀ a, (∃ x, TQ x ∧ untypeL a = canonLetter κ.names x) → ∀ Q,
      M.isLine (stateLoT TD s (stateTrT κ s cur m₀ a Q) (dualLetter a)))
    (hdual : ∀ a, (∃ x, TQ x ∧ untypeL a = canonLetter κ.names x) → ∀ Q, M.isLine (stateLoT TD s Q a))
    (hrow : ∀ a, (∃ x, TQ x ∧ untypeL a = canonLetter κ.names x) → ∀ Q
      (i : Fin ((TD.datum f conj).readerCount (stateLoT TD s (stateTrT κ s cur m₀ a Q) (dualLetter a))))
      (c : Fin M.blocks), ∃ c', 0 < M.mult (stateLoT TD s (stateTrT κ s cur m₀ a Q) (dualLetter a)) i c c') :
    ∀ (a : Letter), (∃ x, TQ x ∧ untypeL a = canonLetter κ.names x) → ∀ (Q : ℕ)
      (ℓg : Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount
        (trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
          (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀)
          (stateCupG TD s f conj (cur := cur) (m₀ := m₀) mate) a Q)),
      (TD.datum f conj).ConsistentNode laws
        (trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀)
          (stateTpT_input TD H s hTC f conj hcs hm₀) (stateTpT_output TD H s hTC f conj hcs hct hm₀)
          (stateCupG TD s f conj (cur := cur) (m₀ := m₀) mate) a Q) ℓg →
      ∀ (h : (TD.datum f conj).Perms)
        (fi : Fin ((TD.datum f conj).readerCount (stateLoT TD s (stateTrT κ s cur m₀ a Q) (dualLetter a))))
        (di : Fin ((TD.datum f conj).readerCount (stateLoT TD s Q a))),
      (fi.val = di.val → ∀ G : M.PRow,
        (∀ r o q, G ⟨[stateLoT TD s (stateTrT κ s cur m₀ a Q) (dualLetter a)] ++
            ([stateCl TD s cur m₀ (stateTrT κ s cur m₀ a Q)] ++ [stateLoT TD s Q a]), r⟩ o q ≠ 0 →
          ∃ σ : SelWord (TD.datum f conj), r.1.1 = SelWord.move (1 : (TD.datum f conj).Perms)⁻¹
            [⟨stateLoT TD s (stateTrT κ s cur m₀ a Q) (dualLetter a), fi⟩] ++ (σ ++ [⟨stateLoT TD s Q a, di⟩])) →
        M.compP ([stateLoT TD s (stateTrT κ s cur m₀ a Q) (dualLetter a)] ++
            ([stateCl TD s cur m₀ (stateTrT κ s cur m₀ a Q)] ++ [stateLoT TD s Q a]))
          (ML.lmat (trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀)
            (stateTpT TD H s hTC f conj cur m₀) (stateTpT_input TD H s hTC f conj hcs hm₀)
            (stateTpT_output TD H s hTC f conj hcs hct hm₀) (stateCupG TD s f conj (cur := cur) (m₀ := m₀) mate) a Q)
            ℓg h) G = 0 →
          ∀ r o q, G ⟨[stateLoT TD s (stateTrT κ s cur m₀ a Q) (dualLetter a)] ++
            ([stateCl TD s cur m₀ (stateTrT κ s cur m₀ a Q)] ++ [stateLoT TD s Q a]), r⟩ o q = 0) ∧
      (¬ fi.val = di.val → ∀ G : M.PRow,
        (∀ r o q, G ⟨[stateLoT TD s (stateTrT κ s cur m₀ a Q) (dualLetter a)] ++
            ([stateCl TD s cur m₀ (stateTrT κ s cur m₀ a Q)] ++ [stateLoT TD s Q a]), r⟩ o q ≠ 0 →
          ∃ σ : SelWord (TD.datum f conj), r.1.1 = SelWord.move (1 : (TD.datum f conj).Perms)⁻¹
            [⟨stateLoT TD s (stateTrT κ s cur m₀ a Q) (dualLetter a), fi⟩] ++ (σ ++ [⟨stateLoT TD s Q a, di⟩])) →
        M.compP ([stateLoT TD s (stateTrT κ s cur m₀ a Q) (dualLetter a)] ++
            ([stateCl TD s cur m₀ (stateTrT κ s cur m₀ a Q)] ++ [stateLoT TD s Q a]))
          (ML.lmat (trGate (stateLoT TD s) (stateCl TD s cur m₀) (stateTrT κ s cur m₀)
            (stateTpT TD H s hTC f conj cur m₀) (stateTpT_input TD H s hTC f conj hcs hm₀)
            (stateTpT_output TD H s hTC f conj hcs hct hm₀) (stateCupG TD s f conj (cur := cur) (m₀ := m₀) mate) a Q)
            ℓg h) G = 0) :=
  trGate_hB laws ML (fun a => ∃ x, TQ x ∧ untypeL a = canonLetter κ.names x)
    (fun a ha Q => (stateTp_laws TD H s hTC f conj hfT hc laws hcs hct hm₀ TQ natT codeT unitT a ha Q).1)
    (fun a ha Q n => (stateTp_laws TD H s hTC f conj hfT hc laws hcs hct hm₀ TQ natT codeT unitT a ha Q).2.1 n)
    (fun a ha Q => (stateTp_laws TD H s hTC f conj hfT hc laws hcs hct hm₀ TQ natT codeT unitT a ha Q).2.2)
    (fun a ha Q n => factorProp_stateCupG TD s f conj mate hfT hc laws ML Q a (hfar a ha Q) (hdual a ha Q)
      (hrow a ha Q) n)
    (fun a _ Q i j hij => killProp_stateCupG TD s f conj mate hfT hc laws Q a i j hij)

end States

end SymPlGH.Record.Direct
