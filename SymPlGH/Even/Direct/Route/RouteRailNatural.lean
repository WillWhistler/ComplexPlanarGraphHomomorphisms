module

public import SymPlGH.Even.Direct.Route.RouteTypedImage
public import SymPlGH.Even.Direct.Even.EvenRouteForced
public import SymPlGH.Even.Direct.LetterCodeCable
public import SymPlGH.Even.Direct.Even.EvenTableVariants
public import SymPlGH.Even.Direct.Regions
public import SymPlGH.Even.Direct.TransportSquares

/-!
# The passages of the rails through the letters are natural at the typed datum

Lemma 14.24 (the gate square
`(p_S^X ⊗ 1)(1 ⊗ h_P^X)(c_(P,S) ⊗ 1) = (1 ⊗ c_(σ_X P,S))(h_P^X ⊗ 1)(1 ⊗ p_S^X)` of every old letter `X` and physical
strand `S`), Section 13 (a physical rail has permutation one, so `.rot` has `d_f = 1`; the typed letters);
Lemma 14.24 (with local codes `P` on entry and `σ_X P` on exit the passage equation is the gate square),
Section 14 (the strip of a strand on an old word) and Theorem 14.1.

A rail passing a letter swaps them, `[x, a] → [a, x]`. Its matrix intertwines the passages of a code through its two
words when the code passes the letter by `hP`, the rail at the output by the passage `σa` of the code through the strand
at the first source of the letter, read backwards, and the rail at the input by the passage `σb` at the last source,
read backwards: the gate square of the letter, inverted at the last source, and the unitarity of the passage at the
first source give the identity (`swap_intertwines_of_gate`). In the datum this is the naturality of the swap for a code
(`EvenDatumCore.wordIntertwines_swap`), and with the gate data at every code it is natural for every code
(`EvenDatumCore.codeNatural_swap`).

At the typed datum of the route, the passage of a rail `a` of permutation one (`s a = 1`) through `z` at the right
lift `ρ` is the swap of the typed letter `z` at the left lift `(s z)⁻¹ ρ` with the typed rail, at `ρ` on the input and
at `(s z)⁻¹ ρ` on the output (`typedRail_words`), natural for every code from its gate data
(`codeNatural_routeRail`). By the bridge the coupon of the route is then natural at the typed datum at every lift
(`routeRail_liftNatural`, the premise `natural` of `liftForced_rotC`). At the typing of the table every physical
strand has permutation one (`tablePerm_of_not_key`, `tablePerm_strand`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker Matrix

/-! ## The swap of a strand past a letter -/

section Swap

variable {X : Type} [Fintype X] {dim : ℕ → ℕ} {q p : ℕ} {hA hP : Blocks ℂ}
  {σa σb : ℕ → ℕ → ℕ → ℕ → ℂ} {z : Letter}

/-- **The swap of a strand past a letter intertwines the passages of a code through its two words** (Lemma 14.24): if
the code passes the letter by `hP`, the strand at the output by `σa` read backwards and the strand at the input by
`σb` read backwards, and the swap reads the strand blocks `hA` of the letter, then the gate square of the letter from
`σa` to `σb`, inverted at `σb`, and the unitarity of `σa` give the intertwining. -/
theorem swap_intertwines_of_gate (gate : LetterGate dim q p hA hP z σa σb) (ua : UnitaryPassage q p σa)
    (ub : UnitaryPassage q p σb) (atom : X ≃ Fin p) {d qi qo : ℕ} (hd : dim z.1 = d) (hi : qi = q) (ho : qo = q)
    (Zb : X → X → Matrix (Fin d) (Fin d) ℂ) (hZ : ∀ l c (i j : Fin d), Zb l c i j = hP z (atom l) (atom c) i j)
    (Rout : X → X → Matrix (Fin qo) (Fin qo) ℂ) (Rin : X → X → Matrix (Fin qi) (Fin qi) ℂ)
    (hRout : ∀ t l (f x : Fin qo), Rout t l f x = σa x (atom l) (atom t) f)
    (hRin : ∀ l' t (f x : Fin qi), Rin l' t f x = σb x (atom t) (atom l') f)
    (F : Matrix (Fin qo × (Fin d × Unit)) (Fin d × (Fin qi × Unit)) ℂ)
    (hF : ∀ (m : Fin qo) (a' a : Fin d) (i : Fin qi), F (m, (a', ())) (a, (i, ())) = hA z i m a' a) (l' l : X) :
    (∑ t, Rout t l ⊗ₖ (Zb l' t ⊗ₖ (1 : Matrix Unit Unit ℂ))) * F =
      F * (∑ t, Zb t l ⊗ₖ (Rin l' t ⊗ₖ (1 : Matrix Unit Unit ℂ))) := by
  subst d qi qo
  ext ⟨o0, o1, ⟨⟩⟩ ⟨i0, i1, ⟨⟩⟩
  -- the left side: the code through the strand at the first source, then through the letter
  have hL : ((∑ t, Rout t l ⊗ₖ (Zb l' t ⊗ₖ (1 : Matrix Unit Unit ℂ))) * F) (o0, (o1, ())) (i0, (i1, ())) =
      (∑ t : X, ∑ x : Fin q, σa x (atom l) (atom t) o0 •
        (letterBlockMatrix dim hP z (atom l') (atom t) * letterBlockMatrix dim hA z i1 x) :
        Matrix (Fin (dim z.1)) (Fin (dim z.1)) ℂ) o1 i0 := by
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, Fintype.sum_unique, Matrix.one_apply_eq, mul_one, hF, hRout, hZ, letterBlockMatrix,
      Matrix.of_apply, Finset.sum_mul, Finset.mul_sum, smul_eq_mul]
    conv_lhs => enter [2, x]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  -- the right side: the code through the letter, then through the strand at the last source
  have hR : (F * (∑ t, Zb t l ⊗ₖ (Rin l' t ⊗ₖ (1 : Matrix Unit Unit ℂ)))) (o0, (o1, ())) (i0, (i1, ())) =
      (∑ t : X, ∑ k : Fin q, σb i1 (atom t) (atom l') k •
        (letterBlockMatrix dim hA z k o0 * letterBlockMatrix dim hP z (atom t) (atom l)) :
        Matrix (Fin (dim z.1)) (Fin (dim z.1)) ℂ) o1 i0 := by
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, Fintype.sum_unique, Matrix.one_apply_eq, mul_one, hF, hRin, hZ, letterBlockMatrix,
      Matrix.of_apply, Finset.mul_sum, smul_eq_mul]
    conv_lhs => enter [2, a]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs => enter [2, t]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  -- the gate square inverted at the last source, contracted by the unitary passage at the first source
  have inner : ∀ (k : Fin q) (lg : Fin p),
      ∑ t : X, ∑ x : Fin q, σa x (atom l) (atom t) o0 • (star (σb k lg (atom l') i1) •
        ∑ f : Fin q, ∑ c : Fin p, σa f c (atom t) x •
          (letterBlockMatrix dim hA z k f * letterBlockMatrix dim hP z lg c)) =
      star (σb k lg (atom l') i1) • (letterBlockMatrix dim hA z k o0 * letterBlockMatrix dim hP z lg (atom l)) := by
    intro k lg
    calc _ = star (σb k lg (atom l') i1) • ∑ f : Fin q, ∑ c : Fin p,
          (∑ t : X, ∑ x : Fin q, σa x (atom l) (atom t) o0 * σa f c (atom t) x) •
            (letterBlockMatrix dim hA z k f * letterBlockMatrix dim hP z lg c) := by
            simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
            rw [sum_comm_22_mod]
            refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun c _ =>
              Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ => ?_
            rw [mul_left_comm]
      _ = star (σb k lg (atom l') i1) • ∑ f : Fin q, ∑ c : Fin p,
          (if f = o0 ∧ c = atom l then (1 : ℂ) else 0) •
            (letterBlockMatrix dim hA z k f * letterBlockMatrix dim hP z lg c) := by
            first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
            refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun c _ => ?_
            rw [show ∑ t : X, ∑ x : Fin q, σa x (atom l) (atom t) o0 * σa f c (atom t) x =
                ∑ y : Fin p, ∑ x : Fin q, σa x (atom l) y o0 * σa f c y x from
                atom.sum_comp (fun y : Fin p => ∑ x : Fin q, σa x (atom l) y o0 * σa f c y x),
              ua.contract_one (atom l) o0 f c]
      _ = _ := by rw [sum_delta_mixed]
  have key : (∑ t : X, ∑ x : Fin q, σa x (atom l) (atom t) o0 •
        (letterBlockMatrix dim hP z (atom l') (atom t) * letterBlockMatrix dim hA z i1 x) :
        Matrix (Fin (dim z.1)) (Fin (dim z.1)) ℂ) =
      ∑ t : X, ∑ k : Fin q, σb i1 (atom t) (atom l') k •
        (letterBlockMatrix dim hA z k o0 * letterBlockMatrix dim hP z (atom t) (atom l)) := by
    calc _ = ∑ t : X, ∑ x : Fin q, ∑ k : Fin q, ∑ lg : Fin p, σa x (atom l) (atom t) o0 •
          (star (σb k lg (atom l') i1) • ∑ f : Fin q, ∑ c : Fin p, σa f c (atom t) x •
            (letterBlockMatrix dim hA z k f * letterBlockMatrix dim hP z lg c)) := by
            refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ => ?_
            rw [letterGate_inverse gate ub (atom l') (atom t) i1 x]
            simp only [Finset.smul_sum]
      _ = ∑ k : Fin q, ∑ lg : Fin p, ∑ t : X, ∑ x : Fin q, σa x (atom l) (atom t) o0 •
          (star (σb k lg (atom l') i1) • ∑ f : Fin q, ∑ c : Fin p, σa f c (atom t) x •
            (letterBlockMatrix dim hA z k f * letterBlockMatrix dim hP z lg c)) :=
            sum_comm_22_mod _
      _ = ∑ k : Fin q, ∑ lg : Fin p, star (σb k lg (atom l') i1) •
          (letterBlockMatrix dim hA z k o0 * letterBlockMatrix dim hP z lg (atom l)) :=
            Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun lg _ => inner k lg
      _ = ∑ lg : Fin p, ∑ k : Fin q, σb i1 lg (atom l') k •
          (letterBlockMatrix dim hA z k o0 * letterBlockMatrix dim hP z lg (atom l)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun lg _ => Finset.sum_congr rfl fun k _ => ?_
            rw [ub.hermitian k lg (atom l') i1]
      _ = _ := (atom.sum_comp (fun lg : Fin p => ∑ k : Fin q, σb i1 lg (atom l') k •
          (letterBlockMatrix dim hA z k o0 * letterBlockMatrix dim hP z lg (atom l)))).symm
  rw [hL, hR, key]

end Swap

/-! ## The swap in the datum -/

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf)

/-- **The gate data of a swap of a strand past a letter, at a code of the datum** (Lemma 14.24):
numbered atoms of the code, the strand blocks `hA` and the code blocks `hP` of a letter `z`, the passages `σa`, `σb`
of the code through the strand at the two sources of the letter with the gate square between them, both unitary; the
code passes the letter `x` of the datum by `hP`, the strand `aout` at the output by `σa` read backwards and the strand
`ain` at the input by `σb` read backwards, and the table `G` of the swap `[x, ain] → [aout, x]` reads the strand
blocks of `z`. -/
def SwapGateData (s : C.sorts) (x ain aout : Letter) (G : List ℕ → List ℕ → K') : Prop :=
  ∃ (p q : ℕ) (atom : C.family.X s ≃ Fin p) (dim : ℕ → ℕ) (z : Letter) (hA hP : Blocks ℂ)
    (σa σb : ℕ → ℕ → ℕ → ℕ → ℂ),
    dim z.1 = C.dim (C.lo x) ∧ C.dim (C.lo ain) = q ∧ C.dim (C.lo aout) = q ∧
    LetterGate dim q p hA hP z σa σb ∧ UnitaryPassage q p σa ∧ UnitaryPassage q p σb ∧
    (∀ l c (i j : Fin (C.dim (C.lo x))), passageBlock ((C.letterCarrier (C.lo x)).pass s) l c i j =
      hP z (atom l) (atom c) i j) ∧
    (∀ t l (f y : Fin (C.dim (C.lo aout))), passageBlock ((C.letterCarrier (C.lo aout)).pass s) t l f y =
      σa y (atom l) (atom t) f) ∧
    (∀ l' t (f y : Fin (C.dim (C.lo ain))), passageBlock ((C.letterCarrier (C.lo ain)).pass s) l' t f y =
      σb y (atom t) (atom l') f) ∧
    ∀ (m : Fin (C.dim (C.lo aout))) (a' a : Fin (C.dim (C.lo x))) (i : Fin (C.dim (C.lo ain))),
      e (G [m, a'] [a, i]) = hA z i m a' a

variable {C}

/-- **A swap with gate data intertwines the passages of the code through its two words** (the square of a letter
with a physical strand). -/
theorem wordIntertwines_swap {s : C.sorts} {x ain aout : Letter} {G : List ℕ → List ℕ → K'}
    (data : C.SwapGateData s x ain aout G) :
    WordIntertwines (wordC (fun a => (C.letterCarrier a).pass s) [C.lo x, C.lo ain])
      (wordC (fun a => (C.letterCarrier a).pass s) [C.lo aout, C.lo x])
      (fun o i => e (G (idxList C.dim [C.lo aout, C.lo x] o) (idxList C.dim [C.lo x, C.lo ain] i))) := by
  obtain ⟨p, q, atom, dim, z, hA, hP, σa, σb, hd, hi, ho, gate, ua, ub, hZ, hRo, hRi, hF⟩ := data
  intro l' l
  rw [passageBlock_wordC_pair, passageBlock_wordC_pair]
  exact swap_intertwines_of_gate gate ua ub atom hd hi ho _ hZ _ _ hRo hRi _
    (fun m a' a i => hF m a' a i) l' l

/-- **A swap with gate data at every code is natural for every code** (Lemma 14.24). -/
theorem codeNatural_swap (k : Fin C.coupons) {x ain aout : Letter} (hw : C.couponWords k = ([x, ain], [aout, x]))
    (data : ∀ s, C.SwapGateData s x ain aout (C.couponTable k)) : C.CodeNatural k := by
  intro s
  show WordIntertwines (wordC (fun a => (C.letterCarrier a).pass s) ((C.couponWords k).1.map C.lo))
    (wordC (fun a => (C.letterCarrier a).pass s) ((C.couponWords k).2.map C.lo))
    (fun o i => e (C.couponTable k (idxList C.dim ((C.couponWords k).2.map C.lo) o)
      (idxList C.dim ((C.couponWords k).1.map C.lo) i)))
  rw [hw]
  exact wordIntertwines_swap (data s)

/-- On a word read by the datum letters of two letters, the canonical letters are those of the two letters. -/
theorem map_canonLetter_of_map_lo {w : Word} {z a : Letter} (hw : w.map C.lo = [C.lo z, C.lo a]) :
    w.map (canonLetter names) = [canonLetter names z, canonLetter names a] := by
  have h : w.map (canonLetter names) = (w.map C.lo).map untypedLetter := by
    rw [List.map_map]
    exact List.map_congr_left fun x _ => (untypedLetter_lo_canon C x).symm
  rw [h, hw]
  simp [untypedLetter_lo_canon]

end EvenDatumCore

/-! ## The rails of the route at the typed datum -/

section RouteRail

variable {L : ExactFieldPresentation} {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ} {V : Type} [Fintype V]
  [DecidableEq V] {TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)}
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} {f : ℂ → L.K} {conj : L.K →+* L.K}
  {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {rotIdx : Letter → Fin C.coupons} {a : Letter}

variable (s) in
/-- **The left lift of the line letter of the passage of a rail through `z` at the right lift `ρ`** (Lemma 13.25,
the rail having permutation one): `(s z)⁻¹ ρ`. -/
def railLineLift (names : List ℕ) (z : Letter) (ρ : Equiv.Perm V) : Equiv.Perm V :=
  (s (canonLetter names z))⁻¹ * ρ

/-- **The typed words of the passage of a rail through a letter** (Section 13): the rail `a` of
permutation one passes `z` at the right lift `ρ` from `[z, a]`, the letter at `(s z)⁻¹ ρ` and the rail at `ρ`, to
`[a, z]`, both at `(s z)⁻¹ ρ`. -/
theorem typedRail_words (hTC : TypedCouponsOf TD s C) (ha : a.1 ∈ κ.names) (hrail : s a = 1)
    (rotIn : ∀ z, (C.couponWords (rotIdx z)).1.map C.lo = [C.lo z, C.lo a])
    (rotOut : ∀ z, (C.couponWords (rotIdx z)).2.map C.lo = [C.lo a, C.lo z]) (z : Letter) (ρ : Equiv.Perm V) :
    TD.couponWords (hTC.num (.inl (rotIdx z, ρ))) =
      ([typedLetter s (canonLetter κ.names z) (railLineLift s κ.names z ρ), typedLetter s a ρ],
        [typedLetter s a (railLineLift s κ.names z ρ),
          typedLetter s (canonLetter κ.names z) (railLineLift s κ.names z ρ)]) := by
  have hcanon : canonLetter κ.names a = a := by simp [canonLetter, canonName, ha]
  rw [(hTC.num_spec _).1]
  show (typedWord s ((C.couponWords (rotIdx z)).1.map (canonLetter κ.names))
      ((LiftedCodes.walk s ((C.couponWords (rotIdx z)).1.map (canonLetter κ.names)))⁻¹ * ρ),
    typedWord s ((C.couponWords (rotIdx z)).2.map (canonLetter κ.names))
      ((LiftedCodes.walk s ((C.couponWords (rotIdx z)).2.map (canonLetter κ.names)))⁻¹ * ρ)) = _
  rw [C.map_canonLetter_of_map_lo (rotIn z), C.map_canonLetter_of_map_lo (rotOut z), hcanon]
  simp only [typedWord, LiftedCodes.walk, hrail, one_mul, mul_one, railLineLift, mul_inv_cancel_left]

/-- **The passage of a rail through a letter at a right lift is natural for every code of the typed
datum** (Lemma 14.24), given its gate data at every code. -/
theorem codeNatural_routeRail (hTC : TypedCouponsOf TD s C) (ha : a.1 ∈ κ.names) (hrail : s a = 1)
    (rotIn : ∀ z, (C.couponWords (rotIdx z)).1.map C.lo = [C.lo z, C.lo a])
    (rotOut : ∀ z, (C.couponWords (rotIdx z)).2.map C.lo = [C.lo a, C.lo z]) (z : Letter) (ρ : Equiv.Perm V)
    (data : ∀ t, TD.SwapGateData t (typedLetter s (canonLetter κ.names z) (railLineLift s κ.names z ρ))
      (typedLetter s a ρ) (typedLetter s a (railLineLift s κ.names z ρ)) (C.couponTable (rotIdx z))) :
    TD.CodeNatural (hTC.num (.inl (rotIdx z, ρ))) := by
  refine TD.codeNatural_swap _ (typedRail_words hTC ha hrail rotIn rotOut z ρ) fun t => ?_
  rw [(hTC.num_spec _).2]
  exact data t

/-- **The passage of a rail through a letter is natural at the typed datum** (Section 13 and Lemma 14.24: `.rot` has
`d_f = 1`; Lemma 14.24): at every lift, given the gate data of the typed passages through `z` at every right lift and
every code; this is the premise `natural` of `liftForced_rotC` at the coupon of `z`. -/
theorem routeRail_liftNatural (hTC : TypedCouponsOf TD s C) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hB1 : B 1 = 1) (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (hfT : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z) (ha : a.1 ∈ κ.names) (hrail : s a = 1)
    (rotIn : ∀ z, (C.couponWords (rotIdx z)).1.map C.lo = [C.lo z, C.lo a])
    (rotOut : ∀ z, (C.couponWords (rotIdx z)).2.map C.lo = [C.lo a, C.lo z]) (z : Letter)
    (data : ∀ ρ t, TD.SwapGateData t (typedLetter s (canonLetter κ.names z) (railLineLift s κ.names z ρ))
      (typedLetter s a ρ) (typedLetter s a (railLineLift s κ.names z ρ)) (C.couponTable (rotIdx z))) :
    RouteLiftNatural TD C f conj s laws B (C.tableCoupon f conj (rotIdx z)) := by
  have hσ : (routeLifted TD f conj s).σ (C.lo a) = 1 := by
    change s (untypedLetter (C.lo a)) = 1
    rw [untypedLetter_lo_canon C a, show canonLetter κ.names a = a by simp [canonLetter, canonName, ha]]
    exact hrail
  have hk : wordPerm (routeLifted TD f conj s).σ ((C.datum f conj).signature.input (C.tableCoupon f conj (rotIdx z))) =
      wordPerm (routeLifted TD f conj s).σ ((C.datum f conj).signature.output (C.tableCoupon f conj (rotIdx z))) := by
    rw [C.tableCoupon_input, C.tableCoupon_output, rotIn, rotOut]
    simp only [wordPerm_cons, wordPerm_nil, hσ, one_mul, mul_one]
  refine (routeLiftNatural_iff_naturalCoupon
    (routeCouponImage hTC mate hf hfT (RingHom.id L.K) (fun _ => rfl)) hB1 _ hk).mpr fun ρ => ?_
  change (TD.datum f conj).NaturalCoupon laws (routeTypedCoupon hTC ρ (C.tableCoupon f conj (rotIdx z)))
  rw [routeTypedCoupon_table]
  exact TD.naturalCoupon_tableCoupon hfT laws _ (codeNatural_routeRail hTC ha hrail rotIn rotOut z ρ (data ρ))

end RouteRail

/-! ## The physical strands of the table have permutation one -/

section TablePerm

open SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator FieldReaderCycle
  SymPlGH.Envelope

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)

/-- **A letter that is the number of no key permutes the variants by one** (Section 13: a physical strand has the
identity permutation): it reads the default key, a pad. -/
theorem tablePerm_of_not_key (x : Letter)
    (hx : ∀ k : EntranceTableKey D period phasePeriod DL DR, tableLetterIndex D DL DR k ≠ x.1) :
    tablePerm D DL DR C fixed finite x = 1 := by
  have hk : keyAt (tableLetterIndex D DL DR) (defaultKey D DL DR C) x.1 = defaultKey D DL DR C :=
    dite_eq_right (fun ⟨k, h⟩ => hx k h)
  unfold tablePerm
  rw [hk]
  rfl

/-- **The physical strands of the table have permutation one** (Section 13): the strands are numbered
after all the keys. -/
theorem tablePerm_strand (sh o : Bool) :
    tablePerm D DL DR C fixed finite
      ((tablePhysicalLabels (Fintype.card (EntranceTableKey D period phasePeriod DL DR))).strand sh, o) = 1 := by
  refine tablePerm_of_not_key D DL DR C fixed finite _ fun k hk => ?_
  have hlt : tableLetterIndex D DL DR k < Fintype.card (EntranceTableKey D period phasePeriod DL DR) :=
    (Fintype.equivFin _ k).isLt
  rw [hk] at hlt
  cases sh <;> simp [PhysicalLabels.strand, tablePhysicalLabels] at hlt

end TablePerm

end SymPlGH.Record.Direct
