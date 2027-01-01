module

public import SymPlGH.Paper.Section17GradingCutState
public import SymPlGH.Paper.Section17SlotsInvertibleAt
public import SymPlGH.Evaluation.Ordinary.Palette.StateNeutralCentre
public import SymPlGH.Evaluation.Ordinary.Palette.StateNeutralCutUnits
public import SymPlGH.Evaluation.Ordinary.Palette.StateGradeLabel
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreNeutralChartBij

/-!
# Section 17.6, the step "Slots, and closures as traces", part (ii), at the cut of the palette with the extras

At the pointed cut category of a selected orbit of the labels of the completed second opening of the palette with
field lines on states with the extras, in the plain case, with an even neutral part whose points pass the crossings
literally and a unitary matrix of cup coordinates, the face labels are the roster labels (`orbitRosterPointed`), the
colour wire of grade `γ` is the image of the scaled pin of the grade reader at `γ`, and the algebra `A_0^a` of grade
zero at a face label `a` is the part of the neutral pin between `a` and `a`.

* `orbitRoster_labelCut_shift`: **the side convention** `a = γ b` (the face label on the left is `γ` times the one on
  the right): `S_a ≅ L(x) ⊗ S_b` for `b` the roster shift of `a` by the label `x`;
* `statePaletteCut_colourWire_exists_perm`: **a colour wire has no multiplicity slot**: the blocks of the algebra of
  grade zero have matrix units of one size, and for the part of grade `γ` of the colour wire between the face labels
  `a` and `b` with `a = γ b` there is a bijection `ρ` of the blocks with `dim Q_{jj'} = [ρ j = j']`;
* `statePaletteCut_colourWire_eq_bot`: at the other pairs of face labels the part is zero.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false

namespace SymPlGH.Paper.Section17

open SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.CompactOpening
open SymPlGH.Tensor.Opening SymPlGH.ComplexDagger SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open SymPlGH.Algebra.SuperStar Module
open scoped Matrix

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

open Lean Meta in
/-- Matches a binder type against an argument type, assigning the metavariables of the binder type; subterms without
metavariables are skipped, and each pair of subterms is visited once. -/
meta partial def readOffMatchC (seen : IO.Ref (Std.HashSet (UInt64 × UInt64))) (p e : Lean.Expr) : MetaM Unit := do
  let p := p.consumeMData
  let e := e.consumeMData
  if !p.hasMVar then return
  let key := (p.hash, e.hash)
  if (← seen.get).contains key then return
  seen.modify (·.insert key)
  match p with
  | .mvar id =>
    if !(← id.isAssigned) && !e.hasLooseBVars then id.assign e
  | .sort u => if let .sort v := e then discard <| isLevelDefEq u v
  | .const n us =>
    if let .const n' vs := e then
      if n == n' && us.length == vs.length then
        for (u, v) in us.zip vs do discard <| isLevelDefEq u v
  | .app .. =>
    let pf := p.getAppFn
    if pf.isMVar then return
    let ef := e.getAppFn.consumeMData
    if p.getAppNumArgs == e.getAppNumArgs && (pf.isConst || pf.isFVar) then
      readOffMatchC seen pf ef
      for (a, b) in p.getAppArgs.zip e.getAppArgs do readOffMatchC seen (← instantiateMVars a) b
  | .forallE _ d b _ =>
    if let .forallE _ d' b' _ := e then
      readOffMatchC seen d d'
      readOffMatchC seen b b'
  | .lam _ d b _ =>
    if let .lam _ d' b' _ := e then
      readOffMatchC seen d d'
      readOffMatchC seen b b'
  | .proj _ i s =>
    if let .proj _ j s' := e then
      if i == j then readOffMatchC seen s s'
  | _ => pure ()

open Lean Meta in
/-- Matches a binder type against an argument type, assigning the metavariables of the binder type. -/
meta def readOffMatchR (p e : Lean.Expr) : MetaM Unit := do
  let seen ← IO.mkRef ({} : Std.HashSet (UInt64 × UInt64))
  readOffMatchC seen (← instantiateMVars p) e

open Lean Meta Elab Term in
/-- `rapp% c a₁ … aₙ`: the constant `c` applied to its explicit arguments `aᵢ` (`_` to read one off); each argument
that is not a `fun` or `by` block is elaborated alone, and the implicit and instance arguments are read off the
argument types by matching them against the binder types, without unification; `fun` and `by` arguments are elaborated
against their binder types once the others are known; the kernel checks the application. -/
local elab "rapp% " c:ident xs:(ppSpace colGt term:max)* : term => do
  let ci ← getConstInfo (← realizeGlobalConstNoOverload c)
  let us ← ci.levelParams.mapM fun _ => mkFreshLevelMVar
  let cty := ci.type.instantiateLevelParams ci.levelParams us
  -- the binders up to the last given explicit argument
  let mut nb := 0
  let mut ne := 0
  let mut t := cty
  while ne < xs.size do
    let .forallE _ _ b bi := t | throwError "rapp%: too many arguments"
    nb := nb + 1
    if bi.isExplicit then ne := ne + 1
    t := b
  let (ms, bis, _) ← forallMetaBoundedTelescope cty nb
  let args : Array Syntax := xs.map (·.raw)
  let mut k := 0
  let mut later : Array (Nat × Syntax) := #[]
  for i in [:ms.size] do
    unless bis[i]!.isExplicit do continue
    let some a := args[k]? | throwError "rapp%: too few arguments"
    k := k + 1
    if a.isOfKind ``Lean.Parser.Term.hole then continue
    let a' := if a.isOfKind ``Lean.Parser.Term.paren then a[1] else a
    if a'.isOfKind ``Lean.Parser.Term.fun || a'.isOfKind ``Lean.Parser.Term.byTactic then
      later := later.push (i, a)
      continue
    let st ← saveState
    let v ← elabTerm a none
    synthesizeSyntheticMVarsNoPostponing
    let v ← instantiateMVars v
    if v.hasExprMVar then
      st.restore
      later := later.push (i, a)
      continue
    let bt ← instantiateMVars (← inferType ms[i]!)
    if bt.hasExprMVar then
      if ← Meta.isProp bt then
        -- proofs: the metavariables that are direct arguments of the statement first
        let p := bt.consumeMData
        let e := (← instantiateMVars (← inferType v)).consumeMData
        if p.getAppFn == e.getAppFn && p.getAppNumArgs == e.getAppNumArgs then
          for (x, y) in p.getAppArgs.zip e.getAppArgs do
            if let .mvar id := x.consumeMData then
              if !(← id.isAssigned) && !y.hasLooseBVars then id.assign y
        -- the remaining metavariables of the statement, by matching it against the type of the proof
        readOffMatchR (← instantiateMVars bt) e
      else readOffMatchR bt (← inferType v)
    ms[i]!.mvarId!.assign v
  unless k == args.size do throwError "rapp%: {args.size} arguments given, {k} used"
  for (i, a) in later do
    let bt ← instantiateMVars (← inferType ms[i]!)
    let v ← elabTermEnsuringType a bt
    synthesizeSyntheticMVarsNoPostponing
    let v ← instantiateMVars v
    if v.hasExprMVar then throwErrorAt a "rapp%: expected a complete argument"
    ms[i]!.mvarId!.assign v
  for i in [:ms.size] do
    let x ← instantiateMVars ms[i]!
    if let .mvar id := x then
      if bis[i]!.isInstImplicit then
        let it ← instantiateMVars (← id.getType)
        -- a local hypothesis of exactly the instance type, before instance search
        let mut found := false
        for li in (← getLocalInstances) do
          unless found do
            if (← instantiateMVars (← inferType li.fvar)) == it then
              id.assign li.fvar
              found := true
        unless found do id.assign (← synthInstance it)
      else throwError "rapp%: argument {i} of {c} not determined"
  -- the universe levels of the type arguments, from the sorts of their values
  for i in [:ms.size] do
    let bt ← instantiateMVars (← inferType ms[i]!)
    if let .sort lu := bt then
      if lu.hasMVar then
        if let .sort lv := (← whnf (← inferType (← instantiateMVars ms[i]!))) then discard <| isLevelDefEq lu lv
  let us ← us.mapM instantiateLevelMVars
  if us.any (·.hasMVar) then throwError "rapp%: universe levels not determined"
  return mkAppN (mkConst ci.name us) (← ms.mapM instantiateMVars)

/-- The leading `let`s of a type unfolded, at the top and under the binders. -/
meta partial def zetaHead : Lean.Expr → Lean.Expr
  | .letE _ _ val body _ => zetaHead (body.instantiate1 val)
  | .forallE n d b bi => .forallE n d (zetaHead b) bi
  | .mdata _ x => zetaHead x
  | e => e

open Lean Meta Elab Tactic in
/-- `rapp_close c a₁ … aₙ`: closes the goal by the constant `c` applied to its explicit arguments `aᵢ` (`_` to read one
off); the conclusion of `c` is first matched against the goal, then the binder types against the types of the given
arguments, each elaborated alone, without unification; the kernel checks the proof. With `with x := e`, the binder `x`
of `c` (implicit or not) is `e`, before any matching. -/
local elab "rapp_close " c:ident xs:(ppSpace colGt term:max)* pf:(" with " ident " := " term)? : tactic =>
    withMainContext do
  let g ← getMainGoal
  let dst ← instantiateMVars (← g.getType)
  let ci ← getConstInfo (← realizeGlobalConstNoOverload c)
  let us ← ci.levelParams.mapM fun _ => mkFreshLevelMVar
  let cty := ci.type.instantiateLevelParams ci.levelParams us
  let (ms, bis, rhs) ← forallMetaTelescope cty
  if let some stx := pf then
    let nm := stx.raw[1].getId
    let v ← Term.elabTerm stx.raw[3] none
    Term.synthesizeSyntheticMVarsNoPostponing
    let v ← instantiateMVars v
    if v.hasExprMVar then throwError "rapp_close: expected a complete value for {nm}"
    let mut ty := cty
    let mut done := false
    for i in [:ms.size] do
      let .forallE bn _ body _ := ty | throwError "rapp_close: expected a binder"
      if !done && bn.eraseMacroScopes == nm then
        ms[i]!.mvarId!.assign v
        done := true
      ty := body
    unless done do throwError "rapp_close: no binder {nm} in {c}"
  readOffMatchR rhs dst
  let args : Array Syntax := xs.map (·.raw)
  let mut k := 0
  for i in [:ms.size] do
    unless bis[i]!.isExplicit do continue
    let some a := args[k]? | throwError "rapp_close: too few arguments"
    k := k + 1
    if a.isOfKind ``Lean.Parser.Term.hole then continue
    let v ← Term.elabTerm a none
    Term.synthesizeSyntheticMVarsNoPostponing
    let v ← instantiateMVars v
    if v.hasExprMVar then throwErrorAt a "rapp_close: expected a complete argument"
    let bt ← instantiateMVars (← inferType ms[i]!)
    if bt.hasExprMVar then
      readOffMatchR bt (zetaHead (← instantiateMVars (← inferType v)))
    if !(← ms[i]!.mvarId!.isAssigned) then ms[i]!.mvarId!.assign v
  unless k == args.size do throwError "rapp_close: {args.size} arguments given, {k} used"
  for i in [:ms.size] do
    let x ← instantiateMVars ms[i]!
    if let .mvar id := x then
      if bis[i]!.isInstImplicit then
        let it ← instantiateMVars (← id.getType)
        let mut found := false
        for li in (← getLocalInstances) do
          unless found do
            if (← instantiateMVars (← inferType li.fvar)) == it then
              id.assign li.fvar
              found := true
        unless found do id.assign (← synthInstance it)
      else throwError "rapp_close: argument {i} of {c} not determined"
  -- the universe levels of the type arguments, from the sorts of their values
  for i in [:ms.size] do
    let bt ← instantiateMVars (← inferType ms[i]!)
    if let .sort lu := bt then
      if lu.hasMVar then
        if let .sort lv := (← whnf (← inferType (← instantiateMVars ms[i]!))) then discard <| isLevelDefEq lu lv
  let us ← us.mapM instantiateLevelMVars
  if us.any (·.hasMVar) then throwError "rapp_close: universe levels not determined"
  let tm := mkAppN (mkConst ci.name us) (← ms.mapM instantiateMVars)
  if tm.hasExprMVar then throwError "rapp_close: incomplete proof"
  g.assign tm
  replaceMainGoal []

universe u v

/-! ## The pinned reader and the pin of its reading -/

/-- **A multiple of the pin of a reading has the label support of the reader pinned there**, every structure of the
category read off the reader (`GeneratedReading.pinned_eq_pin`). -/
theorem labelSupport_smul_pin_of_pinned {Q : Type u} {c : Category.{v} Q} {p : Preadditive Q} {l : Linear ℂ Q}
    {m : MonoidalCategory Q} [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]
    (fd : ∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)) {d : MonoidalDagger Q} {Lab : Type} (Pl : PointedLabels d Lab)
    {ι : Type} {F : Alphabet (Option ι)} (R : GeneratedReading d F) {D : ℕ} (O : OpenedPoints d (R.w (.letter none)) D)
    {y : ι} (rd : F.homSpan (.letter (some y)) (.tensor (.letter none) (.letter (some y)))) (t : Fin D) (z : ℂ)
    {σ : Lab → Lab} (h : Pl.LabelSupport (R.pinned O rd t) σ) :
    Pl.LabelSupport (z • pin d (R.G rd ≫ (R.e (.letter none) (.letter (some y))).hom) (O.pt t)) σ := by
  rw [← GeneratedReading.pinned_eq_pin]
  exact PointedLabels.LabelSupport.smul Pl h z

/-- **A multiple of a pin of the grade reader has the label support of the reader pinned there**, in the form of the
scaled pins `z • statePinA`, every structure of the category read off the reader. -/
theorem labelSupport_smul_statePinA_of_pinned {Q : Type u} {c : Category.{v} Q} {p : Preadditive Q}
    {l : Linear ℂ Q} {m : MonoidalCategory Q} [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]
    (fd : ∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)) {d : MonoidalDagger Q} {Lab : Type} (Pl : PointedLabels d Lab)
    (R : GeneratedReading d (statePalette P words)) {D : ℕ} (O : OpenedPoints d (R.w (.letter none)) D) (t : Fin D)
    (z : ℂ) {σ : Lab → Lab} (h : Pl.LabelSupport (R.pinned O (stateReadA P words) t) σ) :
    Pl.LabelSupport (z • statePinA P words R O t) σ :=
  labelSupport_smul_pin_of_pinned fd Pl R O (stateReadA P words) t z h


/-- The image of a grade times the image of its inverse grade is `1`. -/
theorem mul_gradeIdxInv_apply {Γ ι : Type*} [Group Γ] {f : ι → Γ} (hf : Function.Bijective f) (t : ι) :
    f t * f (gradeIdxInv hf t) = 1 := by
  rw [gradeIdxInv_apply hf, mul_inv_cancel]

/-- **A shift along the inverse grade undoes the shift along the grade**: for shifts `s (lab x)` with
`s (lab (x * y)) = s (lab y) ∘ s (lab x)` and `s (lab 1) = id`, and `tag γ * tag (inv γ) = 1`, the shift along
`inv γ` sends the shift of `a` along `γ` back to `a`. -/
theorem shift_inv_apply_of_mul {ι A B D : Type*} [Monoid A] (tag : ι → A) (inv : ι → ι) (lab : A → B)
    (s : B → D → D) {e : B} (hgh : ∀ γ, tag γ * tag (inv γ) = 1) (he : lab 1 = e) (hs : s e = id)
    (hm : ∀ x y, s (lab (x * y)) = s (lab y) ∘ s (lab x)) :
    ∀ γ a c, s (lab (tag γ)) a = c → s (lab (tag (inv γ))) c = a := by
  intro γ a c hac
  have h := congrFun (hm (tag γ) (tag (inv γ))) a
  rw [hgh, he, hs] at h
  rw [← hac]
  exact h.symm

/-! ## A colour wire without multiplicity slot, for a label support -/

section ColourPerm

variable {P words}
variable {Q : Type u} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {R : GeneratedReading d (statePalette P words)}
  {Lab : Type} (Pl : PointedLabels d Lab) (fd : ∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y))
  {D : ℕ} {gr : Fin D → (R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⟶
    R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  (HF : GradeFactorsA P words R gr) {mulIdx : Fin D → Fin D → Fin D} (hgm : GradedMulR P words R gr mulIdx)
  {t₀ : Fin D} (hl : ∀ h, mulIdx t₀ h = h) (hr : ∀ h, mulIdx h t₀ = h)
  {k : ℕ} {u : Fin k → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  (horth : PointsOrth R u) (hu : pointsProj d u = gr t₀)

include horth in
/-- Orthonormal points of the strand have injective coordinates. -/
theorem coordPt_injective_of_pointsOrth (h1 : 𝟙 (𝟙_ Q) ≠ 0) : Function.Injective (coordPt u) :=
  coordPt_injective horth h1

include horth in
/-- The block sums of matrix units whose sums are the block states of a coordinate algebra are nonzero. -/
theorem blockSum_ne_zero_of_centreBlockState (h1 : 𝟙 (𝟙_ Q) ≠ 0) {Mp : Matrix (Fin k) (Fin k × Fin k) ℂ}
    {ev : Fin k → ℂ} {sN : ℂ} {laws : SymPlGH.CopyPartition.SpecialDaggerFrobeniusMatrix (sN • Mp) (colOf (sN⁻¹ • ev)) 1}
    {hn : star (sN⁻¹ • ev) ⬝ᵥ (sN⁻¹ • ev) = k} {Zb : (coordAlgebra laws hn).EvenBlocks} {n : ℕ}
    (f : Fin Zb.r → Fin n → Fin n → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))))
    (hblk : ∀ l, ∑ p, f l p p = centreBlockState u laws hn Zb l) (hsN : sN ≠ 0) (l : Fin Zb.r) :
    ∑ p, f l p p ≠ 0 := by
  intro h0
  have h := (hblk l).symm.trans h0
  rw [centreBlockState, ← map_zero (coordPt u)] at h
  rcases smul_eq_zero.mp (coordPt_injective_of_pointsOrth horth h1 h) with h3 | h3
  · exact hsN h3
  · exact Zb.ne l h3

/-- **A colour wire has no multiplicity slot**, for the label support `σ` (Section 17.6, the step "Slots, and closures
as traces", part (ii)): there are matrix units `f` of one size `n` for the `r` blocks of the algebra of grade zero, in
the span of the points `u`, such that for every grade `γ` and face labels `a`, `c` with `σ_γ a = c` there is a
bijection `ρ` of the blocks with `dim Q_{jj'} = [ρ j = j']` for the multiplicity spaces of the part of grade `γ`
between `a` and `c`. -/
def ColourPermAt (r : ℕ) (σ : Fin D → Lab → Lab) : Prop :=
  haveI := fd
  ∃ (n : ℕ) (_ : NeZero n)
    (f : Fin r → Fin n → Fin n → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))))
    (hf : StateMatrixUnits P words R f) (hfu : ∀ i p q, ∃ x, f i p q = coordPt u x),
    ∀ (γ : Fin D) (a c : Lab), σ γ a = c →
      ∃ ρ : Fin r ≃ Fin r, ∀ j j',
        finrank ℂ (corner
          (gradeUnitsL Pl f hf (units_lmul_comm HF hgm hl horth hu hfu γ) a c)
          (gradeUnitsR Pl f hf (units_rmul_comm HF hgm hr horth hu hfu γ) a c)
          blkBase blkBase j j') = if ρ j = j' then 1 else 0

/-- **A colour wire has no multiplicity slot** (Section 17.6, the step "Slots, and closures as traces", part (ii)):
matrix units of the algebra of grade zero with nonzero blocks and at least as many units as points, a scaled
coisometry for the product, a label support `σ` of the grade factors, and an inverse of the grades along which `σ` is
inverted, give `ColourPermAt` with these matrix units. -/
theorem colourPermAt_intro {k' : ℂ}
    (hco : CoisometryFamily P words R gr k' mulIdx) {σ : Fin D → Lab → Lab}
    (hσ : ∀ t, Pl.LabelSupport (gr t) (σ t)) {r n : ℕ} [NeZero n]
    {f : Fin r → Fin n → Fin n → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
    (hfu : ∀ i p q, ∃ x, f i p q = coordPt u x) (hf : StateMatrixUnits P words R f)
    (hne : ∀ i, ∑ p, f i p p ≠ 0) (hdim : k ≤ Fintype.card (Fin r) * (n * n)) (inv : Fin D → Fin D)
    (h1 : ∀ γ, mulIdx γ (inv γ) = t₀) (h2 : ∀ γ, mulIdx (inv γ) γ = t₀)
    (h3 : ∀ γ a c, σ γ a = c → σ (inv γ) c = a) :
    ColourPermAt Pl fd HF hgm hl hr horth hu r σ := by
  letI := fd
  exact ⟨n, inferInstance, f, hf, hfu, fun γ a c hac => colourWire_exists_perm Pl HF hgm hl hr horth hu hfu hf hne
    hdim γ (inv γ) (h1 γ) (h2 γ) a c hco hσ hac (h3 γ a c hac)⟩

end ColourPerm

section Link

set_option hygiene false in
local notation "Rχ" => statePaletteReading P words Kc hG char D₁
set_option hygiene false in
local notation "hRχ" => statePaletteReading_unitDetects P words Kc hG char D₁
set_option hygiene false in
local notation "SR" => stateCutReading P words Kf passageUnitary N S (statePaletteReading P words Kc hG char D₁)
  (statePaletteReading_unitDetects P words Kc hG char D₁)
set_option hygiene false in
local notation "SO" => stateCutPoints P words Kf passageUnitary N S (statePaletteReading P words Kc hG char D₁)
  (statePaletteReading_unitDetects P words Kc hG char D₁) (statePalettePoints P words Kc hG char D₁ hK)
set_option hygiene false in
local notation "OCd" => orbitCutDagger (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj
  S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point
set_option hygiene false in
local notation "OC" => OrbitCut (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj
  S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point
set_option hygiene false in
local notation "hb'" => tagGrade_bijective P words Kc hG char G hlabel
set_option hygiene false in
local notation "uN" => stateCutNeutralPt P words Ssym Kf passageUnitary N S (statePaletteReading P words Kc hG char D₁)
  (statePaletteReading_unitDetects P words Kc hG char D₁) (stateNeutralι D₁ τ hsa htw) b
set_option hygiene false in
local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))
set_option hygiene false in
local notation:max "grc " t:max => ((((Real.sqrt G.d : ℝ) : ℂ)) • statePinA P words (SR) (SO) t)
set_option hygiene false in
local notation "act" => completedUnitAction (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj
  S.labels.inverse S.labels.unitIso S.labels.tensorIso


variable {Φ : TypedFamily (liftAlph L P.hdiag P.frt)} {Kin : SymPlGH.Evaluation.Structural.CodeOpeningInput Φ.passage}
  (Kc : CodeOpeningData Φ Kin)
  (hG : ∀ A, PassesExtras (Φ := Φ) (E := LineExtra P words) (t := lineExtraMat P words)
    ((centralImage Kc.J).obj A))
  (char : letI := (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG).openedMonoidal₂
      UnitCharacter (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG).openedDagger₂)
  (D₁ : LetterDuals (liftAlph L P.hdiag P.frt))

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided
  openedRightRigid Extension.openedMonoidal₂ Extension.mapOMonoidal
attribute [local instance] component_congruence component_whisker_stable componentPreadditive componentLinear
  componentMonoidal componentBraided component_monoidal_preadditive component_monoidal_linear
  componentRightRigid componentLeftRigid
attribute [local instance] extended_congruence nullRel_whiskerStable component₂Preadditive
  component₂Linear component₂Monoidal component₂MonoidalPreadditive component₂MonoidalLinear
  to_component₂additive to_component₂linear toComponent₂Monoidal
attribute [local instance] IdempotentCompletion.monoidal IdempotentCompletion.braided karoubiLinear
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] paletteProjectionMonoidal palette₂ProjectionMonoidal paletteInclusionMonoidal
attribute [local instance] projectionInclMonoidal toExtComponentMonoidal CompactOpening.inclusionMonoidal
attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq

variable (G : Kc.OpenedGrades (stateDatum P words Kc hG char)) (hK : Kin.code = codePK P.atoms)
  [RigidCategory (UnitPalette (stateDatum P words Kc hG char))]
  [IsIdempotentComplete (UnitPalette (stateDatum P words Kc hG char))]

attribute [local instance] readingCutOpenedMonoidal readingCutOpenedPreadditive readingCutOpenedLinear
  readingCutInclusion
attribute [local instance] readingCutCompletedMonoidal readingCutCompletedPreadditive readingCutCompletedLinear
  readingCutToCompleted readingCutNKaroubiLinear readingCutNKaroubiMonoidal readingCutNKaroubiPreadditive
  readingCutNKaroubiMonoidalLinear readingCutProjectionMonoidal readingCutProjectionIncl
  readingCutDCProjectionMonoidal readingCutProjectionContractive readingCutProjectionCompleted
  readingCutProjectionCompletedPreadditive readingCutProjectionCompletedLinear readingCutProjectionToCompleted
attribute [local instance] readingCutResolves readingCutCongruence readingCutQuotientMonoidal
  readingCutQuotientProjection readingCutQuotientPreadditive readingCutQuotientLinear readingCutKaroubiMonoidal
  readingCutKaroubiLinear readingCutKaroubiPreadditive readingCutKaroubiMonoidalLinear
  readingCutCutProjectionMonoidal readingCutCutIncl paletteOrbitCutMonoidal
attribute [local instance] paletteOrbitCut_additive paletteOrbitCut_linear

variable {T' : G.paletteGrades.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : UnitPalette (stateDatum P words Kc hG char), (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T'.phase a b • ((G.paletteGrades.projection a).app X ⊗ₘ (G.paletteGrades.projection b).app Y)}
  (Ssym : SymmetryInput G.paletteGrades T' monodromy)

attribute [local instance] gradeSplitInst1 gradeSplitInst2 gradeSplitInst3 gradeSplitInst4 gradeSplitInst5
  gradeSplitInst6 gradeSplitInst7 gradeSplitInst8 gradeSplitInst9 gradeSplitInst10 gradeSplitInst11

variable {J' : G.paletteGrades.Even T' ⥤ Center (UnitPalette₂ (stateDatum P words Kc hG char))} [J'.Braided]
  {dE : MonoidalDagger (G.paletteGrades.Even T')}
  (Kf : DaggerFibre dE (paletteDagger₂ (stateDatum P words Kc hG char)) (centralImage J') Ssym.fib)
  (passageUnitary : ∀ (X : G.paletteGrades.Even T') (Y : UnitPalette₂ (stateDatum P words Kc hG char)),
    (paletteDagger₂ (stateDatum P words Kc hG char)).adjoint (centralPassage J' X Y).hom =
      (centralPassage J' X Y).inv)
  (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [hN : N.TensorContractive]
  {Ab : Type} [Group Ab] (S : CompletedOrbitSelection (completedProjectionNorm N) Ab)

variable (hr : Kin.reader = codeReader P.atoms) (hlabel : Function.Surjective G.label)


variable (hsa : (Kc.componentDagger (stateDatum P words Kc hG char)).adjoint ((G.grades.projection 1).app
      ((toComponent (stateDatum P words Kc hG char)).obj Kc.openedStrand)) =
    (G.grades.projection 1).app ((toComponent (stateDatum P words Kc hG char)).obj Kc.openedStrand))
  (htw : T'.twist.app (stateNeutralObj P words Kc hG char G hsa) = 𝟙 _)
  {n : ℕ} (b : Module.Basis (Fin n) ℂ (Ssym.fib.obj (stateNeutralEven hsa htw)))
  (hb : ∀ i j, fibreCap (F := Ssym.fib) (ε_ (stateNeutralEven hsa htw) ((stateNeutralEven hsa htw)ᘁ))
    (Kf.vectors.conjugate (stateNeutralEven hsa htw) (b i)) (b j) = if i = j then 1 else 0)
  (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
    ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
      g ≫ (completedProjectionNorm N).dagger.adjoint g)

include hr hlabel squares in
/-- **The grade factors at the cut are a complete family of orthogonal self-adjoint idempotents.** -/
theorem statePaletteCut_gradeFactors :
    GradeFactorsA P words (SR) (fun t => grc t) := by
  have hFD0 := orbitCut_finiteHomsAt Ssym Kf passageUnitary N S squares
  change ∀ X Y : OC, @FiniteDimensional ℂ (@Quiver.Hom _ _ X Y) _ _ _ at hFD0
  have hcomp : ∀ g g', ((((Real.sqrt G.d : ℝ) : ℂ)) • statePinA P words (Rχ) (statePalettePoints P words Kc hG char D₁ hK) g) ≫
      ((((Real.sqrt G.d : ℝ) : ℂ)) • statePinA P words (Rχ) (statePalettePoints P words Kc hG char D₁ hK) g') =
      if g = g' then (((Real.sqrt G.d : ℝ) : ℂ)) • statePinA P words (Rχ)
        (statePalettePoints P words Kc hG char D₁ hK) g else 0 := fun g g' => by
    by_cases h : g = g'
    · subst h
      simp only [↓reduceIte]
      rw [statePalette_pinA_idem P words Kc hG char D₁ hK G hr hlabel g]
    · simp only [h, ↓reduceIte]
      rw [statePalette_pinA_orth P words Kc hG char D₁ hK G hr hlabel g g' h]
  refine ⟨fun t => ?_, fun t s hts => ?_, fun t => ?_, ?_⟩
  · have h : grc t ≫
        grc t =
        if t = t then grc t else 0 :=
      rapp% stateCut_pins_comp P words Ssym Kf passageUnitary N S (Rχ) (@statePaletteReading_unitDetects q K _ ι M L P W words Φ Kin Kc hG char D₁)
        (statePalettePoints P words Kc hG char D₁ hK) (((Real.sqrt G.d : ℝ) : ℂ)) hcomp t t
    simp only [↓reduceIte] at h
    exact h
  · have h : grc t ≫
        grc s =
        if t = s then grc t else 0 :=
      rapp% stateCut_pins_comp P words Ssym Kf passageUnitary N S (Rχ) (@statePaletteReading_unitDetects q K _ ι M L P W words Φ Kin Kc hG char D₁)
        (statePalettePoints P words Kc hG char D₁ hK) (((Real.sqrt G.d : ℝ) : ℂ)) hcomp t s
    simp only [hts, ↓reduceIte] at h
    exact h
  · exact rapp% stateCut_pins_adj P words Ssym Kf passageUnitary N S (Rχ) (@statePaletteReading_unitDetects q K _ ι M L P W words Φ Kin Kc hG char D₁)
      (statePalettePoints P words Kc hG char D₁ hK) (((Real.sqrt G.d : ℝ) : ℂ))
      (statePalette_pinA_adj P words Kc hG char D₁ hK G hr hlabel) t
  · exact rapp% stateCut_pins_total P words Ssym Kf passageUnitary N S (Rχ) (@statePaletteReading_unitDetects q K _ ι M L P W words Φ Kin Kc hG char D₁)
      (statePalettePoints P words Kc hG char D₁ hK) (((Real.sqrt G.d : ℝ) : ℂ)) (statePalette_pinA_total P words Kc hG char D₁ hK G hr hlabel)

include hr squares in
/-- **The grade factors at the cut grade the read product**, the indices multiplying as the grades. -/
theorem statePaletteCut_gradedMulR :
    GradedMulR P words (SR) (fun t => grc t)
      (gradeIdxMul (hb')) := by
  have hFD0 := orbitCut_finiteHomsAt Ssym Kf passageUnitary N S squares
  change ∀ X Y : OC, @FiniteDimensional ℂ (@Quiver.Hom _ _ X Y) _ _ _ at hFD0
  exact rapp% stateCut_pins_gradedMulR P words Ssym Kf passageUnitary N S (Rχ) (@statePaletteReading_unitDetects q K _ ι M L P W words Φ Kin Kc hG char D₁)
    (statePalettePoints P words Kc hG char D₁ hK) (((Real.sqrt G.d : ℝ) : ℂ)) (statePalette_gradedMulR P words Kc hG char D₁ G hK hr hlabel)

include hb squares in
/-- **The points of the neutral sector are orthonormal points of the cut reading.** -/
theorem statePaletteCut_neutralOrth
    (τ : centralImage J' ≅ centralImage (G.paletteGrades.evenCenter T') ⋙
      paletteInclusion (stateDatum P words Kc hG char)) [NatTrans.IsMonoidal τ.hom]
    (hτ : ∀ X, (paletteDagger₂ (stateDatum P words Kc hG char)).adjoint (τ.hom.app X) = τ.inv.app X)
    : PointsOrth (SR) (uN) := by
  have hFD0 := orbitCut_finiteHomsAt Ssym Kf passageUnitary N S squares
  change ∀ X Y : OC, @FiniteDimensional ℂ (@Quiver.Hom _ _ X Y) _ _ _ at hFD0
  exact rapp% stateCut_pointsOrth P words Ssym Kf passageUnitary N S (Rχ) (@statePaletteReading_unitDetects q K _ ι M L P W words Φ Kin Kc hG char D₁) (stateNeutralι D₁ τ hsa htw) b hb
    (stateNeutralι_comp_adjoint D₁ τ hτ hsa htw)

include hr hb squares in
/-- **The projection onto the points of the neutral sector is the grade factor of the neutral index.** -/
theorem statePaletteCut_neutralProj
    (τ : centralImage J' ≅ centralImage (G.paletteGrades.evenCenter T') ⋙
      paletteInclusion (stateDatum P words Kc hG char)) [NatTrans.IsMonoidal τ.hom]
    (hτ : ∀ X, (paletteDagger₂ (stateDatum P words Kc hG char)).adjoint (τ.hom.app X) = τ.inv.app X)
    :
    pointsProj (OCd) (uN) = grc (gradeIdxOne (hb')) := by
  have hFD0 := orbitCut_finiteHomsAt Ssym Kf passageUnitary N S squares
  change ∀ X Y : OC, @FiniteDimensional ℂ (@Quiver.Hom _ _ X Y) _ _ _ at hFD0
  exact rapp% stateCut_neutralPt_proj P words Ssym Kf passageUnitary N S (Rχ) (@statePaletteReading_unitDetects q K _ ι M L P W words Φ Kin Kc hG char D₁)
    (statePalettePoints P words Kc hG char D₁ hK) (stateNeutralι D₁ τ hsa htw) b hb
    (stateNeutralι_adjoint_comp_pin (P := P) (words := words) (Kc := Kc) (hG := hG) (char := char)
      (D₁ := D₁) (G := G) (hK := hK) (τ := τ) (hτ := hτ) (hr := hr) (hlabel := hlabel) (hsa := hsa) (htw := htw))

/-- **The side convention of the face labels at the cut** (Section 17.6, "The coordinates are matrices": the face
label on the left of a wire of the class of `x` is `x` times the one on its right): `S_a ≅ L(x) ⊗ S_c` for `c` the
roster shift of `a` by `x`. -/
theorem orbitRoster_labelCut_shift (x : Ab) (a : OrbitRoster S) :
    letI := S.finiteLabels
    letI := act
    Nonempty (orbitLabelCut S x ⊗ (orbitRosterPointed S squares).obj (rosterShift S x a) ≅
      (orbitRosterPointed S squares).obj a) := by
  letI := S.finiteLabels
  letI := act
  have hsh := rapp% orbitLabelCut_shift S squares x
  exact hsh a

include hr hlabel hb in
/-- The matrix units of the blocks of the neutral algebra at the cut, for blocks of one dimension `D`
(`stateNeutralCut_stateMatrixUnits`). -/
theorem statePaletteCut_unitsOfDim
    (τ : centralImage J' ≅ centralImage (G.paletteGrades.evenCenter T') ⋙
      paletteInclusion (stateDatum P words Kc hG char)) [NatTrans.IsMonoidal τ.hom]
    (hτ : ∀ X, (paletteDagger₂ (stateDatum P words Kc hG char)).adjoint (τ.hom.app X) = τ.inv.app X)
    (hC : cupCoord (sectorNeutralMulCoord Kf b (stateNeutralEvenMul hsa htw))
      (sectorNeutralUnitCoord Kf b (stateNeutralEvenUnit hsa htw)) *
    (cupCoord (sectorNeutralMulCoord Kf b (stateNeutralEvenMul hsa htw))
      (sectorNeutralUnitCoord Kf b (stateNeutralEvenUnit hsa htw)))ᴴ = 1)
    (Zb : (coordAlgebra (stateNeutralCut_specialDaggerFrobeniusMatrix P words Kc hG char D₁ G hK Ssym Kf passageUnitary
    τ hτ N S hr hlabel hsa htw b hb)
    (stateNeutralCut_unitNorm P words Kc hG char D₁ G hK Ssym Kf passageUnitary τ hτ N S
      hr hlabel hsa htw b hb hC)).EvenBlocks)
    {Dk : ℕ} (hk : ∀ l, Zb.k l = Dk) :
    type_of% (rapp% stateNeutralCut_stateMatrixUnits P words Kc hG char D₁ G hK Ssym Kf
    passageUnitary τ hτ N S hr hlabel hsa htw b hb hC Zb hk) :=
  rapp% stateNeutralCut_stateMatrixUnits P words Kc hG char D₁ G hK Ssym Kf
    passageUnitary τ hτ N S hr hlabel hsa htw b hb hC Zb hk

end Link

section Labels

set_option hygiene false in
local notation "Rχ" => statePaletteReading P words Kc hG char D₁
set_option hygiene false in
local notation "hRχ" => statePaletteReading_unitDetects P words Kc hG char D₁
set_option hygiene false in
local notation "SR" => stateCutReading P words Kf passageUnitary N S (statePaletteReading P words Kc hG char D₁)
  (statePaletteReading_unitDetects P words Kc hG char D₁)
set_option hygiene false in
local notation "SO" => stateCutPoints P words Kf passageUnitary N S (statePaletteReading P words Kc hG char D₁)
  (statePaletteReading_unitDetects P words Kc hG char D₁) (statePalettePoints P words Kc hG char D₁ hK)
set_option hygiene false in
local notation "OCd" => orbitCutDagger (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj
  S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point
set_option hygiene false in
local notation "OC" => OrbitCut (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj
  S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point
set_option hygiene false in
local notation "hb'" => tagGrade_bijective P words Kc hG char G hlabel
set_option hygiene false in
local notation "uN" => stateCutNeutralPt P words Ssym Kf passageUnitary N S (statePaletteReading P words Kc hG char D₁)
  (statePaletteReading_unitDetects P words Kc hG char D₁) (stateNeutralι D₁ τ hsa htw) b
set_option hygiene false in
local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))
set_option hygiene false in
local notation:max "grc " t:max => ((((Real.sqrt G.d : ℝ) : ℂ)) • statePinA P words (SR) (SO) t)
set_option hygiene false in
local notation "act" => completedUnitAction (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj
  S.labels.inverse S.labels.unitIso S.labels.tensorIso


variable {Φ : TypedFamily (liftAlph L P.hdiag P.frt)} {Kin : SymPlGH.Evaluation.Structural.CodeOpeningInput Φ.passage}
  (Kc : CodeOpeningData Φ Kin)
  (hG : ∀ A, PassesExtras (Φ := Φ) (E := LineExtra P words) (t := lineExtraMat P words)
    ((centralImage Kc.J).obj A))
  (char : letI := (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG).openedMonoidal₂
      UnitCharacter (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG).openedDagger₂)
  (D₁ : LetterDuals (liftAlph L P.hdiag P.frt))

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided
  openedRightRigid Extension.openedMonoidal₂ Extension.mapOMonoidal
attribute [local instance] component_congruence component_whisker_stable componentPreadditive componentLinear
  componentMonoidal componentBraided component_monoidal_preadditive component_monoidal_linear
  componentRightRigid componentLeftRigid
attribute [local instance] extended_congruence nullRel_whiskerStable component₂Preadditive
  component₂Linear component₂Monoidal component₂MonoidalPreadditive component₂MonoidalLinear
  to_component₂additive to_component₂linear toComponent₂Monoidal
attribute [local instance] IdempotentCompletion.monoidal IdempotentCompletion.braided karoubiLinear
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] paletteProjectionMonoidal palette₂ProjectionMonoidal paletteInclusionMonoidal
attribute [local instance] projectionInclMonoidal toExtComponentMonoidal CompactOpening.inclusionMonoidal
attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq

variable (G : Kc.OpenedGrades (stateDatum P words Kc hG char)) (hK : Kin.code = codePK P.atoms)
  [RigidCategory (UnitPalette (stateDatum P words Kc hG char))]
  [IsIdempotentComplete (UnitPalette (stateDatum P words Kc hG char))]

attribute [local instance] readingCutOpenedMonoidal readingCutOpenedPreadditive readingCutOpenedLinear
  readingCutInclusion
attribute [local instance] readingCutCompletedMonoidal readingCutCompletedPreadditive readingCutCompletedLinear
  readingCutToCompleted readingCutNKaroubiLinear readingCutNKaroubiMonoidal readingCutNKaroubiPreadditive
  readingCutNKaroubiMonoidalLinear readingCutProjectionMonoidal readingCutProjectionIncl
  readingCutDCProjectionMonoidal readingCutProjectionContractive readingCutProjectionCompleted
  readingCutProjectionCompletedPreadditive readingCutProjectionCompletedLinear readingCutProjectionToCompleted
attribute [local instance] readingCutResolves readingCutCongruence readingCutQuotientMonoidal
  readingCutQuotientProjection readingCutQuotientPreadditive readingCutQuotientLinear readingCutKaroubiMonoidal
  readingCutKaroubiLinear readingCutKaroubiPreadditive readingCutKaroubiMonoidalLinear
  readingCutCutProjectionMonoidal readingCutCutIncl paletteOrbitCutMonoidal
attribute [local instance] paletteOrbitCut_additive paletteOrbitCut_linear

variable {T' : G.paletteGrades.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : UnitPalette (stateDatum P words Kc hG char), (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T'.phase a b • ((G.paletteGrades.projection a).app X ⊗ₘ (G.paletteGrades.projection b).app Y)}
  (Ssym : SymmetryInput G.paletteGrades T' monodromy)

attribute [local instance] gradeSplitInst1 gradeSplitInst2 gradeSplitInst3 gradeSplitInst4 gradeSplitInst5
  gradeSplitInst6 gradeSplitInst7 gradeSplitInst8 gradeSplitInst9 gradeSplitInst10 gradeSplitInst11

variable {J' : G.paletteGrades.Even T' ⥤ Center (UnitPalette₂ (stateDatum P words Kc hG char))} [J'.Braided]
  {dE : MonoidalDagger (G.paletteGrades.Even T')}
  (Kf : DaggerFibre dE (paletteDagger₂ (stateDatum P words Kc hG char)) (centralImage J') Ssym.fib)
  (passageUnitary : ∀ (X : G.paletteGrades.Even T') (Y : UnitPalette₂ (stateDatum P words Kc hG char)),
    (paletteDagger₂ (stateDatum P words Kc hG char)).adjoint (centralPassage J' X Y).hom =
      (centralPassage J' X Y).inv)
  (τ : centralImage J' ≅ centralImage (G.paletteGrades.evenCenter T') ⋙
    paletteInclusion (stateDatum P words Kc hG char)) [NatTrans.IsMonoidal τ.hom]
  (hτ : ∀ X, (paletteDagger₂ (stateDatum P words Kc hG char)).adjoint (τ.hom.app X) = τ.inv.app X)
  (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [hN : N.TensorContractive]
  (S : CompletedOrbitSelection (completedProjectionNorm N)
    (InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib))))

variable (hr : Kin.reader = codeReader P.atoms) (hlabel : Function.Surjective G.label)


variable (hsa : (Kc.componentDagger (stateDatum P words Kc hG char)).adjoint ((G.grades.projection 1).app
      ((toComponent (stateDatum P words Kc hG char)).obj Kc.openedStrand)) =
    (G.grades.projection 1).app ((toComponent (stateDatum P words Kc hG char)).obj Kc.openedStrand))
  (htw : T'.twist.app (stateNeutralObj P words Kc hG char G hsa) = 𝟙 _)
  {n : ℕ} (b : Module.Basis (Fin n) ℂ (Ssym.fib.obj (stateNeutralEven hsa htw)))
  (hb : ∀ i j, fibreCap (F := Ssym.fib) (ε_ (stateNeutralEven hsa htw) ((stateNeutralEven hsa htw)ᘁ))
    (Kf.vectors.conjugate (stateNeutralEven hsa htw) (b i)) (b j) = if i = j then 1 else 0)
  (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
    ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
      g ≫ (completedProjectionNorm N).dagger.adjoint g)

include hr in
/-- **The grade factor of `γ` at the cut joins a face label `a` only to the roster shift of `a` by the label of the
grade of `γ`.** -/
theorem statePaletteCut_labelSupport
    (hL : ∀ x, S.labels.obj x = (completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).obj
    ((IdempotentCompletion.liftFunctor (mapOpened (centralImage (G.paletteGrades.evenCenter T'))
      (centralImage J') (paletteInclusion (stateDatum P words Kc hG char)) τ Ssym.fib)).obj x.obj))
    (hS : StructuralPointedPalette Ssym)
    (plain : ∀ a : InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib)),
    (GradeProjectors.toStructuralGrading (GradeProjectors.karoubi (GradeProjectors.opened
      (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib G.paletteGrades
      (GradeProjectors.evenCenter_neutral G.paletteGrades T')))).labelGrade
        (openedKaroubiUnit_scalarSimple (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib) a = 1 → a = 1)
    (t : Fin (Fintype.card Kc.Point)) :
    letI := S.finiteLabels
    letI := act
    (orbitRosterPointed S squares).LabelSupport (grc t)
      (rosterShift S (gradeLabelOf Ssym hS (tagGrade P words Kc hG char G hlabel t))) := by
  letI := S.finiteLabels
  letI := act
  have hFD0 := orbitCut_finiteHomsAt Ssym Kf passageUnitary N S squares
  change ∀ X Y : OC, @FiniteDimensional ℂ (@Quiver.Hom _ _ X Y) _ _ _ at hFD0
  have hFD1 : ∀ X Y : OC, FiniteDimensional ℂ (X ⟶ Y) := hFD0
  have hg := rapp% statePaletteCut_gradeLabel P words Kc hG char D₁ hK G Ssym Kf passageUnitary τ N S hr hL hS plain
    hlabel squares t
  have h := rapp% orbitRosterPointed_labelSupport Kf passageUnitary N S squares hg
  rapp_close labelSupport_smul_statePinA_of_pinned P words hFD1 _ _ _ _ _ h

set_option maxHeartbeats 8000000 in
include hr hlabel hτ hb in
/-- **A colour wire has no multiplicity slot** (Section 17.6, the step "Slots, and closures as traces", part (ii)), at
the cut of the palette with the extras: the blocks of the algebra of grade zero have matrix units `f` of one size, in
the span of the points of the neutral sector; and for the part of grade `γ` of the colour wire between the face labels
`a` on its left and `c` on its right with `a = γ c` (`c` the roster shift of `a` by the label `L(γ)` of the grade of
`γ`, so that `S_a ≅ L(γ) ⊗ S_c`, `orbitRoster_labelCut_shift`), there is a bijection `ρ` of the blocks such that the
multiplicity space `Q_{jj'}` has dimension `1` for `j' = ρ j` and is zero otherwise (`ColourPermAt`). -/
theorem statePaletteCut_colourWire_exists_perm
    (hvac : (statePaletteReading P words Kc hG char D₁).e₀.inv ≫
      (statePaletteReading P words Kc hG char D₁).G (stateCodeVacuum P words) =
    (statePalettePoints P words Kc hG char D₁ hK).pt (gradeIdxOne (tagGrade_bijective P words Kc hG char G hlabel)))
    (hscale : pzScale P * ((((Real.sqrt G.d : ℝ) : ℂ))⁻¹) ^ 20 =
    (((Real.sqrt (Fintype.card G.Γ) : ℝ) : ℂ)) * star (((Real.sqrt (Fintype.card G.Γ) : ℝ) : ℂ)))
    (hC : cupCoord (sectorNeutralMulCoord Kf b (stateNeutralEvenMul hsa htw))
      (sectorNeutralUnitCoord Kf b (stateNeutralEvenUnit hsa htw)) *
    (cupCoord (sectorNeutralMulCoord Kf b (stateNeutralEvenMul hsa htw))
      (sectorNeutralUnitCoord Kf b (stateNeutralEvenUnit hsa htw)))ᴴ = 1)
    (Zb : (coordAlgebra (stateNeutralCut_specialDaggerFrobeniusMatrix P words Kc hG char D₁ G hK Ssym Kf passageUnitary
    τ hτ N S hr hlabel hsa htw b hb)
    (stateNeutralCut_unitNorm P words Kc hG char D₁ G hK Ssym Kf passageUnitary τ hτ N S
      hr hlabel hsa htw b hb hC)).EvenBlocks)
    (hL : ∀ x, S.labels.obj x = (completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).obj
    ((IdempotentCompletion.liftFunctor (mapOpened (centralImage (G.paletteGrades.evenCenter T'))
      (centralImage J') (paletteInclusion (stateDatum P words Kc hG char)) τ Ssym.fib)).obj x.obj))
    (hS : StructuralPointedPalette Ssym)
    (plain : ∀ a : InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib)),
    (GradeProjectors.toStructuralGrading (GradeProjectors.karoubi (GradeProjectors.opened
      (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib G.paletteGrades
      (GradeProjectors.evenCenter_neutral G.paletteGrades T')))).labelGrade
        (openedKaroubiUnit_scalarSimple (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib) a = 1 → a = 1)
    (hpass : PointsPass (SR) (uN)) :
    haveI : ∀ X Y : OC, @FiniteDimensional ℂ (@Quiver.Hom _ _ X Y) _ _ _ :=
      orbitCut_finiteHomsAt Ssym Kf passageUnitary N S squares
    letI := S.finiteLabels
    letI := act
    rapp% ColourPermAt (orbitRosterPointed S squares) (orbitCut_finiteHomsAt Ssym Kf passageUnitary N S squares)
      (statePaletteCut_gradeFactors P words Kc hG char D₁ G hK Ssym Kf passageUnitary N S hr hlabel squares)
      (statePaletteCut_gradedMulR P words Kc hG char D₁ G hK Ssym Kf passageUnitary N S hr hlabel squares)
      (gradeIdxMul_one_left (hb')) (gradeIdxMul_one_right (hb'))
      (statePaletteCut_neutralOrth P words Kc hG char D₁ G Ssym Kf passageUnitary N S hsa htw b hb squares τ hτ)
      (statePaletteCut_neutralProj P words Kc hG char D₁ G hK Ssym Kf passageUnitary N S hr hlabel hsa htw b hb
        squares τ hτ)
      Zb.r ((fun γ => rosterShift S (gradeLabelOf Ssym hS (tagGrade P words Kc hG char G hlabel γ))) :
        Fin (Fintype.card Kc.Point) → OrbitRoster S → OrbitRoster S) := by
  have hFD0 := orbitCut_finiteHomsAt Ssym Kf passageUnitary N S squares
  change ∀ X Y : OC, @FiniteDimensional ℂ (@Quiver.Hom _ _ X Y) _ _ _ at hFD0
  have hFD1 : ∀ X Y : OC, FiniteDimensional ℂ (X ⟶ Y) := hFD0
  letI := S.finiteLabels
  letI := act
  have hbd := rapp% stateNeutralCut_blockDim P words Kc hG char D₁ G hK Ssym Kf passageUnitary τ hτ N
    S hr hlabel hvac hscale hsa htw b hb hC Zb (rapp% crossFlips_of_pass hpass)
  obtain ⟨Dk, hDk0, hk⟩ := hbd
  have hmu := rapp% statePaletteCut_unitsOfDim P words Kc hG char D₁ G hK Ssym Kf passageUnitary N S hr hlabel
    hsa htw b hb τ hτ hC Zb hk
  obtain ⟨cc, f, hf, hk', hblk, -, hfu⟩ := hmu
  have hB : NeZero (Nat.sqrt Dk) := ⟨(Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero hDk0)).ne'⟩
  have hne := rapp% blockSum_ne_zero_of_centreBlockState (statePaletteCut_neutralOrth P words Kc hG char D₁ G Ssym
    Kf passageUnitary N S hsa htw b hb squares τ hτ) (orbitCut_unit_ne_zero S) f hblk
    (sqrt_card_grades_ne_zero (G := G))
  have hdim : n ≤ Fintype.card (Fin Zb.r) * (Nat.sqrt Dk * Nat.sqrt Dk) := by
    have hs := Zb.N_eq_sum_k
    simp only [hk', Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
    rw [Fintype.card_fin, ← sq]
    exact hs.le
  have h1 := gradeIdxMul_inv_right (hb')
  have h2 := gradeIdxMul_inv_left (hb')
  have e2 : gradeLabelOf Ssym hS 1 = 1 := by
    have h := gradeLabelOf_mul Ssym hS plain 1 1
    rw [mul_one] at h
    exact mul_left_cancel (h.symm.trans (mul_one _).symm)
  have hgh := mul_gradeIdxInv_apply (hb')
  have hm := rapp% stateCut_gradeShift_mul Ssym Kf passageUnitary N S hS plain squares
  have h3 := rapp% shift_inv_apply_of_mul (tagGrade P words Kc hG char G hlabel) (gradeIdxInv (hb'))
    (gradeLabelOf Ssym hS) (rosterShift S) hgh e2 (rosterShift_one (S := S)) hm
  have hSup := rapp% statePaletteCut_labelSupport P words Kc hG char D₁ G hK Ssym Kf passageUnitary τ N S hr hlabel
    squares hL hS plain
  rapp_close colourPermAt_intro _ _ _ _ _ _ _ _
    (statePaletteCut_coisometry P words Kc hG char D₁ G hK Ssym Kf passageUnitary N S hr hlabel squares)
    hSup hfu hf hne hdim (gradeIdxInv (hb')) h1 h2 h3

include hr in
/-- **The colour wire is zero at the other pairs of face labels** (Section 17.6, the step "Slots, and closures as
traces", part (ii)): the part of grade `γ` between `a` on the left and `c` on the right vanishes unless `a = γ c`. -/
theorem statePaletteCut_colourWire_eq_bot
    (hL : ∀ x, S.labels.obj x = (completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).obj
    ((IdempotentCompletion.liftFunctor (mapOpened (centralImage (G.paletteGrades.evenCenter T'))
      (centralImage J') (paletteInclusion (stateDatum P words Kc hG char)) τ Ssym.fib)).obj x.obj))
    (hS : StructuralPointedPalette Ssym)
    (plain : ∀ a : InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib)),
    (GradeProjectors.toStructuralGrading (GradeProjectors.karoubi (GradeProjectors.opened
      (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib G.paletteGrades
      (GradeProjectors.evenCenter_neutral G.paletteGrades T')))).labelGrade
        (openedKaroubiUnit_scalarSimple (GradeProjectors.evenCenter G.paletteGrades T') Ssym.fib) a = 1 → a = 1)
    (γ : Fin (Fintype.card Kc.Point)) (a c : OrbitRoster S)
    (hac : c ≠ rosterShift S (gradeLabelOf Ssym hS (tagGrade P words Kc hG char G hlabel γ)) a) :
    gradePart (orbitRosterPointed S squares) (grc γ) a c =
      ⊥ := by
  letI := S.finiteLabels
  letI := act
  have hs := rapp% statePaletteCut_labelSupport P words Kc hG char D₁ G hK Ssym Kf passageUnitary τ N S hr hlabel
    squares hL hS plain γ
  rapp_close gradePart_eq_bot_of_support hs hac

end Labels

end SymPlGH.Paper.Section17
