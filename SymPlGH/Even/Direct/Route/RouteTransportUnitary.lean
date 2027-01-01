module

public import SymPlGH.Even.Direct.Route.RouteTransportGates
public import SymPlGH.Even.Direct.Route.RouteTransportCode
public import SymPlGH.Even.Direct.Typed.TypedWordKeeps
public import SymPlGH.Decision.Even.Exist.BankCurrents

/-!
# The letter transports of the route are unitary at the typed datum

Section 14: the cable `C_X` is the composite of the passage `u` on the rail `A` and its genuine mate on the rail `A^v`,
a unitary, and the restriction `beta_(X,M) : X (x) M -> N (x) X` is an actual
unitary; the currents of a bank have the dimension of its chart (Section 14); the reader square of the
travelling letter (Lemmas 14.24 and 14.34).

At the route the complex matrix of the typed transport of a bank current `m` through an old letter `x` at a lift has
the entries of the letter transport `β` of the table (`routeTD_transportMatrix_entry`), whose columns are orthonormal:
the cable of the letter is unitary by the magic laws and maps `x ⊗ M` into `N ⊗ x` (`routeLetterBeta_isometry`, from
`letterTransport_isometry`). So the matrix is an isometry (`routeTD_transportMatrix_isometry`), and, the transported
current being a current of the same bank, of the dimension of its chart, it is square, hence unitary
(`routeTD_transportMatrix_coisometry`). At the states of the route, with the bank letters as the currents and the old
letters as the travelling class, these are the hypotheses of the range condition of the transport gates: the
coisometry (`routeTD_stateTp_coisometry`), the naturality for every code (`routeTD_stateTp_codeNatural`) and the code
form of the reader square of the travelling letter (`routeTD_stateTp_letterCode`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle
open scoped Matrix

/-! ## The letter transports of the route -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping)

/-- **The letter transport of a bank current through an old letter has orthonormal columns** (Section 14): the cable
of the letter through `End(A_s)` is unitary by the magic laws of its blocks and maps `x ⊗ M` into `N ⊗ x`, read in the
orthonormal coordinates of the two currents. -/
theorem routeLetterBeta_isometry (x : Letter) (hx : x.1 ∈ (routeLetters X).oldLetters) (s : Bool) (m : ℕ)
    (hm : m ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s)
    (c c' a a' : ℕ) (hc : c < (routeLetters X).dim x.1) (hc' : c' < (routeLetters X).dim x.1)
    (ha : a < (routeLetters X).dim m) (ha' : a' < (routeLetters X).dim m) :
    ∑ n : Fin ((routeLetters X).dim ((routeLetters X).letterTr x m)), ∑ j : Fin ((routeLetters X).dim x.1),
      star ((routeLetters X).letterBeta x m n.val j.val c' a') * (routeLetters X).letterBeta x m n.val j.val c a =
        if c' = c ∧ a' = a then 1 else 0 := by
  rw [(routeLetters X).letterTr_of_mem s x m hm, (routeLetters X).letterBeta_of_mem s x m hm]
  exact SymPlGH.Decision.Even.Exist.letterTransport_isometry
    (fun j i a b => ((routeLetters X).magic s).selfAdjoint x hx j i a b)
    (fun j k i hj hk hi a b ha hb => (routeLetters X).pass_colOrth s x hx j i k a b hj hi hk ha hb)
    (fun j hj a b ha hb => ((routeLetters X).magic s).row x hx j hj a b ha hb) ((routeLetters X).strandCoord s m)
    ((routeLetters X).strandCoord s ((routeLetters X).shoreTr s x m))
    (fun a a' ha ha' => (routeLetters X).strandCoord_orthonormal s m hm a' a ha' ha)
    ((routeLetters X).shore_range s x hx m hm).1 hc hc' ha ha'

/-- **The entries of the complex matrix of a typed transport of the route** (Section 14 and Lemma 14.24): at a bank
current `m`, an old letter `x` and a lift `ρ`, those of the letter transport of the table. -/
theorem routeTD_transportMatrix_entry (x : Letter) (hx : x.1 ∈ (routeLetters X).oldLetters) (m : ℕ)
    (hm : m ∈ (routeLetters X).bankLetterList) (ρ : Equiv.Perm (ClassVariant D DL DR C))
    {a b d : Fin (2 * (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names).length)}
    (hin : ((routeTD X R).couponWords ((routeTypedCouponsOf X R).num
      (.inl ((routeCouponsAt X R).transIdx x m, ρ)))).1.map (routeTD X R).lo = [a, b])
    (hout : ((routeTD X R).couponWords ((routeTypedCouponsOf X R).num
      (.inl ((routeCouponsAt X R).transIdx x m, ρ)))).2.map (routeTD X R).lo = [d, a])
    (hb : (routeTD X R).dim b = (routeLetters X).dim m)
    (o : WordIdx (routeTD X R).dim [d, a]) (i : WordIdx (routeTD X R).dim [a, b]) :
    (routeTD X R).transportMatrix _ hin hout o i =
      (routeLetters X).K.complexEmbedding ((routeLetters X).letterBeta x m o.1.val o.2.1.val i.1.val i.2.1.val) := by
  refine (transportMatrix_apply _ _ hin hout _ _).trans ?_
  rw [((routeTypedCouponsOf X R).num_spec _).2]
  change (routeLetters X).K.complexEmbedding ((routeDatumAt X R).couponTable ((routeCouponsAt X R).transIdx x m)
    [o.1.val, o.2.1.val] [i.1.val, i.2.1.val]) = _
  rw [routeTransport_table X R x hx m hm _ _ _ _ (i.2.1.isLt.trans_eq hb)]

/-- **The complex matrix of a typed transport of the route is an isometry** (Section 14): its columns are orthonormal,
those of the letter transport, read in the dimensions of the typed letters. -/
theorem routeTD_transportMatrix_isometry (x : Letter) (hx : x.1 ∈ (routeLetters X).oldLetters) (m : ℕ)
    (hm : m ∈ (routeLetters X).bankLetterList) (ρ : Equiv.Perm (ClassVariant D DL DR C))
    {a b d : Fin (2 * (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names).length)}
    (hin : ((routeTD X R).couponWords ((routeTypedCouponsOf X R).num
      (.inl ((routeCouponsAt X R).transIdx x m, ρ)))).1.map (routeTD X R).lo = [a, b])
    (hout : ((routeTD X R).couponWords ((routeTypedCouponsOf X R).num
      (.inl ((routeCouponsAt X R).transIdx x m, ρ)))).2.map (routeTD X R).lo = [d, a])
    (ha : (routeTD X R).dim a = (routeLetters X).dim x.1) (hb : (routeTD X R).dim b = (routeLetters X).dim m)
    (hd : (routeTD X R).dim d = (routeLetters X).dim ((routeLetters X).letterTr x m)) :
    ((routeTD X R).transportMatrix _ hin hout)ᴴ * (routeTD X R).transportMatrix _ hin hout = 1 := by
  obtain ⟨s, A, hA⟩ := (routeLetters X).mem_bankLetterList.mp hm
  have hms : m ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s :=
    ⟨A, hA⟩
  ext ⟨c, a₁, u⟩ ⟨c', a₂, u'⟩
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, routeTD_transportMatrix_entry X R x hx m hm ρ hin hout hb,
    Fintype.sum_prod_type, Fintype.sum_unique]
  have hiso := routeLetterBeta_isometry X x hx s m hms c'.val c.val a₂.val a₁.val (c'.isLt.trans_eq ha)
    (c.isLt.trans_eq ha) (a₂.isLt.trans_eq hb) (a₁.isLt.trans_eq hb)
  have e := congrArg (routeLetters X).K.complexEmbedding hiso
  simp only [map_sum, map_mul, (routeLetters X).star_emb] at e
  have hsum : ∑ n : Fin ((routeTD X R).dim d), ∑ j : Fin ((routeTD X R).dim a),
      star ((routeLetters X).K.complexEmbedding ((routeLetters X).letterBeta x m n.val j.val c.val a₁.val)) *
        (routeLetters X).K.complexEmbedding ((routeLetters X).letterBeta x m n.val j.val c'.val a₂.val) =
      ∑ n : Fin ((routeLetters X).dim ((routeLetters X).letterTr x m)), ∑ j : Fin ((routeLetters X).dim x.1),
      star ((routeLetters X).K.complexEmbedding ((routeLetters X).letterBeta x m n.val j.val c.val a₁.val)) *
        (routeLetters X).K.complexEmbedding ((routeLetters X).letterBeta x m n.val j.val c'.val a₂.val) :=
    Fintype.sum_equiv (finCongr hd) _ _ fun n => Fintype.sum_equiv (finCongr ha) _ _ fun j => rfl
  refine (hsum.trans e).trans ?_
  by_cases hcc : (c, a₁, u) = (c', a₂, u')
  · have h1 : c = c' := congrArg Prod.fst hcc
    have h2 : a₁ = a₂ := congrArg (fun p => p.2.1) hcc
    have hcond : c.val = c'.val ∧ a₁.val = a₂.val := ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
    simp only [hcond, hcc, and_self, ↓reduceIte, map_one]
  · have hne : ¬ (c.val = c'.val ∧ a₁.val = a₂.val) := fun ⟨h1, h2⟩ =>
      hcc (by rw [Fin.ext h1, Fin.ext h2, Subsingleton.elim u u'])
    simp only [hne, hcc, ↓reduceIte, map_zero]

/-- **The complex matrix of a typed transport of the route is unitary** (Section 14: `β_(X,M)` is an actual unitary):
an isometry between index sets in bijection, the transported current having the dimension of the current. -/
theorem routeTD_transportMatrix_coisometry (x : Letter) (hx : x.1 ∈ (routeLetters X).oldLetters) (m : ℕ)
    (hm : m ∈ (routeLetters X).bankLetterList) (ρ : Equiv.Perm (ClassVariant D DL DR C))
    {a b d : Fin (2 * (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names).length)}
    (hin : ((routeTD X R).couponWords ((routeTypedCouponsOf X R).num
      (.inl ((routeCouponsAt X R).transIdx x m, ρ)))).1.map (routeTD X R).lo = [a, b])
    (hout : ((routeTD X R).couponWords ((routeTypedCouponsOf X R).num
      (.inl ((routeCouponsAt X R).transIdx x m, ρ)))).2.map (routeTD X R).lo = [d, a])
    (ha : (routeTD X R).dim a = (routeLetters X).dim x.1) (hb : (routeTD X R).dim b = (routeLetters X).dim m)
    (hd : (routeTD X R).dim d = (routeLetters X).dim ((routeLetters X).letterTr x m)) :
    (routeTD X R).transportMatrix _ hin hout * ((routeTD X R).transportMatrix _ hin hout)ᴴ = 1 := by
  obtain ⟨s, A, hA⟩ := (routeLetters X).mem_bankLetterList.mp hm
  have hms : m ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s :=
    ⟨A, hA⟩
  have hdb : (routeTD X R).dim d = (routeTD X R).dim b := by
    rw [hd, hb]
    exact SymPlGH.Decision.Even.Exist.dim_strandBank (routeLetters X) s _ _
      ((routeLetters X).letterTr_mem s x m hms) hms
  exact (Matrix.mul_eq_one_comm_of_equiv
    (((Equiv.prodCongr (finCongr hdb) (Equiv.prodPUnit _)).trans (Equiv.prodComm _ _)).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.prodPUnit _).symm)).symm).mp
    (routeTD_transportMatrix_isometry X R x hx m hm ρ hin hout ha hb hd)

/-! ## At the states of the route -/

/-- The bank letters are names of the route. -/
theorem routeTD_bankName {m : ℕ} (hm : m ∈ (routeLetters X).bankLetterList) : m ∈ (routeKeyData X R).names :=
  routeNames_old X R _ (routeBankLetter_old X R hm)

/-- **The typed letter before a state of an old letter has the dimension of the letter.** -/
theorem routeTD_dim_stateLo (x : Letter) (hx : x.1 ∈ (routeLetters X).oldLetters) (M : ℕ) :
    (routeTD X R).dim (stateLo (routeTD X R) (tablePerm D DL DR C X.fixed X.finite) M x) =
      (routeLetters X).dim x.1 := by
  have hcx : canonLetter (routeKeyData X R).names x = x := Prod.ext (canonName_of_mem (routeNames_old X R _ hx)) rfl
  unfold stateLo
  rw [hcx]
  exact routeTD_dim_old X R x hx _

/-- **The typed current of a state with a bank current has the dimension of the current.** -/
theorem routeTD_dim_stateCl {m₀ : ℕ} (hm₀ : m₀ ∈ (routeLetters X).bankLetterList) (M : ℕ) :
    (routeTD X R).dim (stateCl (routeTD X R) (tablePerm D DL DR C X.fixed X.finite)
        (· ∈ (routeLetters X).bankLetterList) m₀ M) =
      (routeLetters X).dim (stateCur (· ∈ (routeLetters X).bankLetterList) m₀ M) := by
  have hc := cur_stateCur (cur := (· ∈ (routeLetters X).bankLetterList)) hm₀ M
  have hcm : canonLetter (routeKeyData X R).names (stateCur (· ∈ (routeLetters X).bankLetterList) m₀ M, false) =
      (stateCur (· ∈ (routeLetters X).bankLetterList) m₀ M, false) :=
    Prod.ext (canonName_of_mem (routeTD_bankName X R hc)) rfl
  unfold stateCl
  rw [hcm]
  exact routeTD_dim_old X R _ (routeBankLetter_old X R hc) _

/-- **The typed transported current at a state has the dimension of the transported current.** -/
theorem routeTD_dim_stateClTr {m₀ : ℕ} (hm₀ : m₀ ∈ (routeLetters X).bankLetterList) (x : Letter)
    (hx : x.1 ∈ (routeLetters X).oldLetters) (M : ℕ) :
    (routeTD X R).dim (stateCl (routeTD X R) (tablePerm D DL DR C X.fixed X.finite)
        (· ∈ (routeLetters X).bankLetterList) m₀
        (stateTr (routeKeyData X R) (tablePerm D DL DR C X.fixed X.finite) (· ∈ (routeLetters X).bankLetterList) m₀
          x M)) =
      (routeLetters X).dim ((routeLetters X).letterTr x (stateCur (· ∈ (routeLetters X).bankLetterList) m₀ M)) := by
  have hc := cur_stateCur (cur := (· ∈ (routeLetters X).bankLetterList)) hm₀ M
  have hN := routeCur_closed X R _ hc x
  have htr : routeTr (routeKeyData X R) x (stateCur (· ∈ (routeLetters X).bankLetterList) m₀ M) =
      (routeLetters X).letterTr x (stateCur (· ∈ (routeLetters X).bankLetterList) m₀ M) := by
    have h := (routeTrW X R [x] (fun a ha => by rw [List.mem_singleton.mp ha]; exact hx) _ hc).1
    simpa only [trW] using h
  have hcN : canonLetter (routeKeyData X R).names
      (routeTr (routeKeyData X R) x (stateCur (· ∈ (routeLetters X).bankLetterList) m₀ M), false) =
      (routeTr (routeKeyData X R) x (stateCur (· ∈ (routeLetters X).bankLetterList) m₀ M), false) :=
    Prod.ext (canonName_of_mem (routeTD_bankName X R hN)) rfl
  rw [stateCl_stateTr (routeTD X R) (fun x' m' hm' => routeCur_closed X R m' hm' x') hm₀, hcN,
    routeTD_dim_old X R _ (routeBankLetter_old X R hN), htr]

/-- **The coisometry of the letter transports at the states of the route** (Section 14): with the bank letters as the
currents, the complex matrix of the letter transport at every state of an old letter satisfies `B Bᴴ = 1`; the
hypothesis `unitT` of `routeTrGate_hB` at the route. -/
theorem routeTD_stateTp_coisometry {m₀ : ℕ} (hm₀ : m₀ ∈ (routeLetters X).bankLetterList) (x : Letter)
    (hx : x.1 ∈ (routeLetters X).oldLetters) (M : ℕ)
    (hin : ((routeTD X R).couponWords (stateTpIdx (routeTD X R) (routeCouponsAt X R)
      (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X R) (· ∈ (routeLetters X).bankLetterList) m₀
        x M)).1.map (routeTD X R).lo =
      [stateLo (routeTD X R) (tablePerm D DL DR C X.fixed X.finite) M x,
        stateCl (routeTD X R) (tablePerm D DL DR C X.fixed X.finite) (· ∈ (routeLetters X).bankLetterList) m₀ M])
    (hout : ((routeTD X R).couponWords (stateTpIdx (routeTD X R) (routeCouponsAt X R)
      (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X R) (· ∈ (routeLetters X).bankLetterList) m₀
        x M)).2.map (routeTD X R).lo =
      [stateCl (routeTD X R) (tablePerm D DL DR C X.fixed X.finite) (· ∈ (routeLetters X).bankLetterList) m₀
          (stateTr (routeKeyData X R) (tablePerm D DL DR C X.fixed X.finite) (· ∈ (routeLetters X).bankLetterList) m₀
            x M),
        stateLo (routeTD X R) (tablePerm D DL DR C X.fixed X.finite) M x]) :
    (routeTD X R).transportMatrix _ hin hout * ((routeTD X R).transportMatrix _ hin hout)ᴴ = 1 :=
  routeTD_transportMatrix_coisometry X R x hx _ (cur_stateCur (cur := (· ∈ (routeLetters X).bankLetterList)) hm₀ M)
    _ hin hout (routeTD_dim_stateLo X R x hx M) (routeTD_dim_stateCl X R hm₀ M) (routeTD_dim_stateClTr X R hm₀ x hx M)

/-- **The naturality of the letter transports at the states of the route for every code**
(Section 14 and Lemmas 14.24 and 14.34):
the hypothesis `natT` of `routeTrGate_hB` at the route. -/
theorem routeTD_stateTp_codeNatural {m₀ : ℕ} (hm₀ : m₀ ∈ (routeLetters X).bankLetterList) (x : Letter)
    (hx : x.1 ∈ (routeLetters X).oldLetters) (M : ℕ) :
    (routeTD X R).CodeNatural (stateTpIdx (routeTD X R) (routeCouponsAt X R) (tablePerm D DL DR C X.fixed X.finite)
      (routeTypedCouponsOf X R) (· ∈ (routeLetters X).bankLetterList) m₀ x M) :=
  routeTD_codeNatural_transport X R x hx _ (cur_stateCur (cur := (· ∈ (routeLetters X).bankLetterList)) hm₀ M) _

/-- **The code form of the reader square of the travelling letter at the states of the route**
(Lemmas 14.24 and 14.34): `routeTD_transport_letterCode` at the canonical letter and name of an old
letter and a bank current, which are
the letter and the current, read at the letters of the state; the hypothesis `codeT` of `routeTrGate_hB` at the route.
-/
theorem routeTD_stateTp_letterCode {m₀ : ℕ} (hm₀ : m₀ ∈ (routeLetters X).bankLetterList) (x : Letter)
    (hx : x.1 ∈ (routeLetters X).oldLetters) (M : ℕ)
    (hin : ((routeTD X R).couponWords (stateTpIdx (routeTD X R) (routeCouponsAt X R)
      (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X R) (· ∈ (routeLetters X).bankLetterList) m₀
        x M)).1.map (routeTD X R).lo =
      [stateLo (routeTD X R) (tablePerm D DL DR C X.fixed X.finite) M x,
        stateCl (routeTD X R) (tablePerm D DL DR C X.fixed X.finite) (· ∈ (routeLetters X).bankLetterList) m₀ M])
    (hout : ((routeTD X R).couponWords (stateTpIdx (routeTD X R) (routeCouponsAt X R)
      (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X R) (· ∈ (routeLetters X).bankLetterList) m₀
        x M)).2.map (routeTD X R).lo =
      [stateCl (routeTD X R) (tablePerm D DL DR C X.fixed X.finite) (· ∈ (routeLetters X).bankLetterList) m₀
          (stateTr (routeKeyData X R) (tablePerm D DL DR C X.fixed X.finite) (· ∈ (routeLetters X).bankLetterList) m₀
            x M),
        stateLo (routeTD X R) (tablePerm D DL DR C X.fixed X.finite) M x]) :
    (routeTD X R).LetterCode (stateLo (routeTD X R) (tablePerm D DL DR C X.fixed X.finite) M x)
      (stateCl (routeTD X R) (tablePerm D DL DR C X.fixed X.finite) (· ∈ (routeLetters X).bankLetterList) m₀ M)
      (stateCl (routeTD X R) (tablePerm D DL DR C X.fixed X.finite) (· ∈ (routeLetters X).bankLetterList) m₀
        (stateTr (routeKeyData X R) (tablePerm D DL DR C X.fixed X.finite) (· ∈ (routeLetters X).bankLetterList) m₀
          x M))
      ((routeTD X R).transportMatrix _ hin hout) := by
  have hc := cur_stateCur (cur := (· ∈ (routeLetters X).bankLetterList)) hm₀ M
  have hxn : canonLetter (routeKeyData X R).names x = x := Prod.ext (canonName_of_mem (routeNames_old X R _ hx)) rfl
  have hmn : canonName (routeKeyData X R).names (stateCur (· ∈ (routeLetters X).bankLetterList) m₀ M) =
      stateCur (· ∈ (routeLetters X).bankLetterList) m₀ M := canonName_of_mem (routeTD_bankName X R hc)
  have hxo : (canonLetter (routeKeyData X R).names x).1 ∈ (routeLetters X).oldLetters := by rw [hxn]; exact hx
  have hmb : canonName (routeKeyData X R).names (stateCur (· ∈ (routeLetters X).bankLetterList) m₀ M) ∈
      (routeLetters X).bankLetterList := by rw [hmn]; exact hc
  have hN := routeCur_closed X R _ hc x
  have hNn : canonName (routeKeyData X R).names
      (routeTr (routeKeyData X R) x (stateCur (· ∈ (routeLetters X).bankLetterList) m₀ M)) =
      routeTr (routeKeyData X R) x (stateCur (· ∈ (routeLetters X).bankLetterList) m₀ M) :=
    canonName_of_mem (routeTD_bankName X R hN)
  have hcN : canonLetter (routeKeyData X R).names
      (routeTr (routeKeyData X R) x (stateCur (· ∈ (routeLetters X).bankLetterList) m₀ M), false) =
      (routeTr (routeKeyData X R) x (stateCur (· ∈ (routeLetters X).bankLetterList) m₀ M), false) := Prod.ext hNn rfl
  have hk : (routeTypedCouponsOf X R).num (.inl ((routeCouponsAt X R).transIdx (canonLetter (routeKeyData X R).names x)
      (canonName (routeKeyData X R).names (stateCur (· ∈ (routeLetters X).bankLetterList) m₀ M)),
        stateLift (ClassVariant D DL DR C) M)) =
      stateTpIdx (routeTD X R) (routeCouponsAt X R) (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X R)
        (· ∈ (routeLetters X).bankLetterList) m₀ x M := by
    rw [hxn, hmn]
    rfl
  have hb : (routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite)
      (canonName (routeKeyData X R).names (stateCur (· ∈ (routeLetters X).bankLetterList) m₀ M), false)
      (tablePerm D DL DR C X.fixed X.finite (canonLetter (routeKeyData X R).names x) *
        railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names x
          (stateLift (ClassVariant D DL DR C) M))) =
      stateCl (routeTD X R) (tablePerm D DL DR C X.fixed X.finite) (· ∈ (routeLetters X).bankLetterList) m₀ M := by
    unfold stateCl railLineLift
    rw [mul_inv_cancel_left]
    rfl
  have hd : (routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite)
      (routeTr (routeKeyData X R) (canonLetter (routeKeyData X R).names x)
        (canonName (routeKeyData X R).names (stateCur (· ∈ (routeLetters X).bankLetterList) m₀ M)), false)
      (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names x
        (stateLift (ClassVariant D DL DR C) M))) =
      stateCl (routeTD X R) (tablePerm D DL DR C X.fixed X.finite) (· ∈ (routeLetters X).bankLetterList) m₀
        (stateTr (routeKeyData X R) (tablePerm D DL DR C X.fixed X.finite) (· ∈ (routeLetters X).bankLetterList) m₀
          x M) := by
    rw [stateCl_stateTr (routeTD X R) (fun x' m' hm' => routeCur_closed X R m' hm' x') hm₀ x M]
    unfold railLineLift
    rw [hxn, hmn, hcN]
  exact EvenDatumCore.letterCode_transport_congr hk rfl hb hd
    (routeTD_transport_letterCode X R (routeTD_rail_letterCode X R) x hxo
      (stateCur (· ∈ (routeLetters X).bankLetterList) m₀ M) hmb (stateLift (ClassVariant D DL DR C) M)) hin hout

end Route

end SymPlGH.Record.Direct
