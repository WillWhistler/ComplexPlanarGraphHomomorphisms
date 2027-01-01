module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreValues
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSitesVisits
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegAssembly
public import SymPlGH.Evaluation.Odd.Record.Core.CoreStripReads
public import SymPlGH.Evaluation.Odd.Record.Core.CoreStripTurns

/-!
# The read descriptors of the island cores of the route have the forms of the core labels

Lemmas 14.36 and 14.37, with Lemma 12.4.

The read descriptors of the labels of the island cores are those of the visited cores followed by the readings of the
word subdivisions. The facts of a visited core at the route (`RouteCoreAt`) are the places and the shapes of its
readings at the walk of the cores of the route (`CoreReadPlaces`, `CoreReadShapes`) at the turn tuples of the oracle
of the walk of the text, the kinds of the tokens of its reached visits, and the labels of its input letter and of its
closure; the facts of the descriptors (`RouteCoreHData`) list the descriptors, and give every reading of a word
subdivision as an injective image of a code of a variable of the root. Every read descriptor then has a form of
`RouteCoreLabelCover` (`routeCoreHData_cover`): a descriptor of a core lies at the place of its tokens
(`descPos_append_spec`), it is the input letter, the closure or a reading at a site of the walk of the core, and every
site is the root token of a reached visit (`coreVisitSites_reached`). So the segment of the labels of the island cores
is congruent (`routeCoreHData_congruent`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Complexity.Structured

section CoreCover

attribute [local instance] Classical.propDecidable


variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm V) (laws : (C.datum f conj).Laws) {q : ℕ}
  (C₀ : EvenDatumCore K' e names dimOf)
  (A : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (act : Equiv.Perm V → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (readers : Fin (C₀.datum f conj).letters → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo l a) = readers a)
  (hq : (C.datum f conj).slotWidth ≤ q) {d : ℕ} (code : (C.datum f conj).Perms ↪ Fin d)
  (hrd : ∀ a, (C.datum f conj).readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d)
  (M : MoritaLines (C.datum f conj) laws)
  (τ : Equiv.Perm V → Equiv.Perm (Σ t, Fin ((C.datum f conj).slots t)))
  (X : CompressedExpansion (C₀.datum f conj).signature) (Asel : SymPlGH.Evaluation.Odd.Record.SelAlg (C.datum f conj))
  (Φ : Finset (C.datum f conj).sorts) (words : List GroupWordNode) (op : Fin q → Fin q → Fin q → Fin q)
  (hop : TwistOperation ((C.datum f conj).sortFrame hq Φ) op)
  (couponOutL : Equiv.Perm V → Fin (C₀.datum f conj).signature.coupons → (C.datum f conj).Perms → TSel readers →
    TSel readers)
  (carries : Fin (C₀.datum f conj).signature.coupons → Bool) (island : CExpr (C₀.datum f conj).signature → Bool)
  {Context : Type} (arity : Context → ℕ)
  (RW : Context → RouteWalkAt C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
    couponOutL carries island)
  (harity : ∀ x, arity x = ∑ j, LiftedLetters.textWidth (routeLiftedU C f conj s C₀) laws hq (RW x).e₀
    (CExpr.selectOf X (RW x).ws (RW x).hE) j)

set_option hygiene false in
/-- The cast of a context. -/
local notation "𝕔" x => routeCast C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The selection algebras at the cast tuples of a context. -/
local notation "𝔸" x => routeAL C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The output handles at the cast tuples of a context. -/
local notation "ℍ" x => routeHoutL C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The domain at the cast tuples of a context. -/
local notation "𝔻" x => RouteD C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The root at the cast tuples of a context. -/
local notation "ℝ" x => routeWalkRoot C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op
  hop couponOutL carries island arity RW harity x

set_option hygiene false in
/-- The oracle at the cast tuples of a context. -/
local notation "𝕆" x => routeO C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The walk of the island cores at a context. -/
local notation "𝕎𝕂" x => routeRecordCoreWalk C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ
  words op hop couponOutL carries island arity RW harity x

set_option hygiene false in
/-- The turn tuples of the oracle of the walk of the text at the cast tuples of a context. -/
local notation "𝕋" x => fun (c : CExpr (C₀.datum f conj).signature) (off : ℕ) (_ : Equiv.Perm V)
  (a : Fin (arity x) → Fin q) => oracleTurns hrd Asel ((𝕆 x) a) c off

/-- The read descriptor of a core as a descriptor of the labels with the readings of the word subdivisions. -/
abbrev liftDesc {Ξ : Type} (dsc : ℕ × ℕ × Ξ) : ℕ × ℕ × (Ξ × Option ℕ) := (dsc.1, dsc.2.1, (dsc.2.2, none))

variable {Kmax Omax : ℕ} {eΞ : BitEncoding (CoreShape Kmax Omax)} {bits : BitEncoding Context} {r : ℕ} {Θ : Type}
  {eΘ : BitEncoding Θ} (Kd : DescLabels bits q r arity (stripDescBits eΞ) eΘ)
  {lawsE : (C.datum f conj).Laws} (ME : MoritaLines (C.datum f conj) lawsE) (hsizeE : ∀ b, 0 < ME.size b)
  (Λ : Type) [CommGroup Λ] (val : Λ →* L.Kˣ)

/-- **The facts of a visited core at the route** (Lemmas 14.36 and 14.37), at the core `y = (p, U, a, ρ)`: the
island core reached by the walk of the text with its composite `.comp cl U`; the places and the shapes of the
readings of the walk of the core from the second arm of the composite, at the turn tuples of the oracle of the walk
of the text, the place of a reading being the place of its tokens (`descPos`); the kinds of the tokens of the
reached visits; the label of the input letter, the single letter of the input selected word of the core, and the
label of the codes of the closure with its turn tuple. -/
structure RouteCoreAt (x : Context) (leafL : ℕ → Bool) (carriesC : Fin (C₀.datum f conj).signature.coupons → Bool)
    (kindAt : ℕ → ℕ) (y : ℕ × CExpr (C₀.datum f conj).signature × ℕ × Equiv.Perm V) : Type where
  t : ℕ
  vr : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (arity x) → Fin q) (fun z => ((𝔸 x) z).Sel) d
  hv : RowVisitsAt code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) vr t
  cl : CExpr (C₀.datum f conj).signature
  U : CExpr (C₀.datum f conj).signature
  hn : vr.node = .comp cl U
  hy : y = (EvenProg.rootAt t vr.node, U, t + cl.tokens.length, vr.ρ)
  β : ℕ
  Ev : CoreEval (𝕎𝕂 x) ME hsizeE Λ val
  ok : Equiv.Perm V → Fin ME.blocks → Prop
  localL : ℕ → Bool
  stripL : ℕ → Bool
  nC : ℕ
  ξ : ℕ → CoreShape Kmax Omax
  posD : ℕ → Fin ME.blocks → ℕ
  tokOfBlock : ℕ → ℕ
  hdir : coreDirN Ev.P + 1 ≤ r
  HP : CoreReadPlaces (𝕎𝕂 x) Ev ok (𝔻 x) localL stripL leafL nC carriesC (𝕋 x) (𝕋 x) ξ
    (descPos (Kd.readP.run x) y.1) posD tokOfBlock (Kd.readP.run x) Kd.valsProgram.run (Kd.labR x) (Kd.dirP.run x)
    (Kd.labD x) hdir (CoreVisit.armCR (𝕎𝕂 x) (EvenProg.rowCoreVisit (𝕎𝕂 x) vr) cl U, t + cl.tokens.length, β)
  HS : CoreReadShapes (𝕎𝕂 x) Ev (𝔻 x) localL stripL leafL nC carriesC (𝕋 x) (𝕋 x) ξ tokOfBlock
    (EvenProg.rowCoreVisit (𝕎𝕂 x) vr) cl U (t + cl.tokens.length) β
  hkind : ∀ p, CoreReachedAt (𝕎𝕂 x) Ev leafL nC carriesC
      (CoreVisit.armCR (𝕎𝕂 x) (EvenProg.rowCoreVisit (𝕎𝕂 x) vr) cl U, t + cl.tokens.length, β) p →
    (kindAt (EvenProg.rootAt p.2.1 p.1.row.node) = 0 → coreKind localL stripL leafL p.1.row.node = .leaf) ∧
    (kindAt (EvenProg.rootAt p.2.1 p.1.row.node) = 1 → ∃ f₁ g₁, p.1.row.node = .comp f₁ g₁ ∧
      coreKind localL stripL leafL (.comp f₁ g₁) = .local ∧
      tokOfBlock (coreArmBlock (𝕎𝕂 x) Ev leafL nC carriesC p.2.2 f₁) = EvenProg.rootAt p.2.1 p.1.row.node)
  hin : ∃ inL : (Fin (arity x) → Fin q) → Σ a : Fin (C₀.datum f conj).letters, Fin (readers a),
    (∀ a, (𝔻 x) a → ((𝔸 x) a).den (vr.σ a) = [inL a]) ∧
    ∃ dsc, (Kd.readP.run x)[descPos (Kd.readP.run x) y.1 y.1]? = some dsc ∧
      ∀ a, (𝔻 x) a → (Kd.labR x dsc a : ℕ) =
        valueCode readers d (CoreShape.inLetter (Kmax := Kmax) (Omax := Omax)) (coreInValue (d := d) (inL a))
  hcl : ∃ dsc, (Kd.readP.run x)[descPos (Kd.readP.run x) y.1 (y.2.2.1 - 1)]? = some dsc ∧
    ∃ k : Fin (Kmax + 1),
      (∀ a, (𝔻 x) a → ((vr.y a).take (nVars cl) ++ oracleTurns hrd Asel ((𝕆 x) a) cl vr.off).length = k) ∧
      ∀ a, (𝔻 x) a → (Kd.labR x dsc a : ℕ) = valueCode readers d (CoreShape.closure (Omax := Omax) k)
        (coreClosureValue (EvenProg.rowCoreVisit (𝕎𝕂 x) vr) cl (oracleTurns hrd Asel ((𝕆 x) a) cl vr.off) a)

/-- **The facts of the read descriptors of the island cores at the route** (Lemma 14.36): the read descriptors are
those of the visited cores `cores`, as descriptors without a variable, followed by the readings `strips` of the word
subdivisions; the tokens of the descriptors of the cores are distinct; every visited core has its facts
(`RouteCoreAt`); and the label of every reading of a word subdivision is on the domain an injective image of a code
of a variable of the root or of a turn of the oracle at the root. -/
structure RouteCoreHData (x : Context) : Type 1 where
  leafL : ℕ → Bool
  carriesC : Fin (C₀.datum f conj).signature.coupons → Bool
  kindAt : ℕ → ℕ
  shapeAt : ℕ → Equiv.Perm V → CoreShape Kmax Omax
  ξIn : CoreShape Kmax Omax
  cores : List (ℕ × CExpr (C₀.datum f conj).signature × ℕ × Equiv.Perm V)
  strips : List (ℕ × ℕ × (CoreShape Kmax Omax × Option ℕ))
  hread : Kd.readP.run x = (cores.flatMap (coreReadDescs (RW x).inProgram (RW x).outP carriesC (isLeafC leafL) kindAt shapeAt
    ξIn)).map liftDesc ++ strips
  hnd : ((cores.flatMap (coreReadDescs (RW x).inProgram (RW x).outP carriesC (isLeafC leafL) kindAt shapeAt ξIn)).map
    fun d => (d.1, d.2.1)).Nodup
  core : ∀ y ∈ cores, RouteCoreAt C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
    couponOutL carries island arity RW harity Kd ME hsizeE Λ val x leafL carriesC kindAt y
  hstrip : ∀ dsc ∈ strips, ∃ (j : ℕ) (φ : Option (Fin d) → Fin r), Function.Injective φ ∧
    ((∀ a, (𝔻 x) a → Kd.labR x dsc a = φ ((List.ofFn ((RW x).cz ((𝕔 x) a)))[j]?)) ∨
      ∀ a, (𝔻 x) a → Kd.labR x dsc a = φ ((oracleTurns hrd Asel ((𝕆 x) a) (RW x).c (RW x).off₀)[j]?))

/-- The codes of a node reached by the walk of the text are at most its variables (`RowVisits.y_eq`). -/
theorem routeVisit_y_length_le (x : Context)
    {vr : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (arity x) → Fin q) (fun z => ((𝔸 x) z).Sel) d}
    (hv : RowVisits code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) vr)
    (a : Fin (arity x) → Fin q) :
    (vr.y a).length ≤ nVars vr.node := by
  obtain ⟨vb, -, h⟩ := RowVisits.y_eq hv (fun b => by
    show (List.ofFn ((RW x).cz ((𝕔 x) b))).length ≤ nVars (RW x).c
    rw [List.length_ofFn]
    exact (CExpr.length_varKinds X (RW x).ws (RW x).c (RW x).hE).ge)
  rw [h a]
  exact List.length_take_le _ _

/-- **Every read descriptor of the island cores has a form of the core labels** (Lemma 14.36): a descriptor
of a visited core lies at the place of its tokens (`descPos_append_spec`); it is the input letter, the closure, or a
reading at a site of the walk of the core with the kind code `0` or `1`, the root token of a reached leaf or local
composite (`coreVisitSites_reached`), whose label is the code of its value (`CoreReadPlaces`) at its shape
(`CoreReadShapes`); a reading of a word subdivision is an injective image of a code of a variable or of a turn of
the root. -/
theorem routeCoreHData_cover (x : Context)
    (Hd : RouteCoreHData C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop couponOutL
      carries island arity RW harity Kd ME hsizeE Λ val x) :
    ∀ dsc ∈ Kd.readP.run x, RouteCoreLabelCover C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel
      Φ words op hop couponOutL carries island arity RW harity x (Kd.labR x dsc) ∨
      ∃ (j : ℕ) (φ : Option (Fin d) → Fin r), Function.Injective φ ∧
        ∀ a, (𝔻 x) a → Kd.labR x dsc a = φ ((oracleTurns hrd Asel ((𝕆 x) a) (RW x).c (RW x).off₀)[j]?) := by
  intro dsc hdsc
  have hread := Hd.hread
  rw [hread] at hdsc
  rcases List.mem_append.mp hdsc with hc | hs
  · obtain ⟨d0, hd0, rfl⟩ := List.mem_map.mp hc
    obtain ⟨y, hy, hdy⟩ := List.mem_flatMap.mp hd0
    have hnd' : (((Hd.cores.flatMap (coreReadDescs (RW x).inProgram (RW x).outP Hd.carriesC (isLeafC Hd.leafL) Hd.kindAt
        Hd.shapeAt Hd.ξIn)).map liftDesc).map fun d => (d.1, d.2.1)).Nodup := by
      rw [List.map_map]
      exact Hd.hnd
    have hpos : (Kd.readP.run x)[descPos (Kd.readP.run x) d0.1 d0.2.1]? = some (liftDesc d0) := by
      rw [hread]
      exact descPos_append_spec hnd' (List.mem_map_of_mem hd0)
    let Cy := Hd.core y hy
    have hDx : PreservesRelation op (𝔻 x) := preservesRelation_comp op (𝕔 x) (fun _ _ _ => rfl) (RW x).hD
    rcases mem_coreReadDescs_cases (RW x).inProgram (RW x).outP Hd.carriesC (isLeafC Hd.leafL) Hd.kindAt Hd.shapeAt Hd.ξIn
      y hdy with rfl | rfl | ⟨ts, hts, hk, rfl⟩
    · obtain ⟨inL, hinL, dsc', hdsc', hlab⟩ := Cy.hin
      have e : dsc' = liftDesc (y.1, y.1, Hd.ξIn) := Option.some.inj (hdsc'.symm.trans hpos)
      subst e
      exact Or.inl (RouteCoreLabelCover.inLetter Cy.hv inL hinL hlab)
    · obtain ⟨dsc', hdsc', k, hk, hlab⟩ := Cy.hcl
      have e : dsc' = liftDesc (y.1, y.2.2.1 - 1, Hd.shapeAt (y.2.2.1 - 1) y.2.2.2) :=
        Option.some.inj (hdsc'.symm.trans hpos)
      subst e
      have hfit := routeCoreStart_fits C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op
        hop couponOutL carries island arity RW harity x Cy.hv.row_visits
      refine Or.inl <| RouteCoreLabelCover.closure Cy.hv Cy.hn k (k - turnLen (RW x).wp Cy.cl) (fun a ha => ?_) hk hlab
      have h1 := hk a ha
      have h2 := hfit a ha
      rw [Cy.hn] at h2
      rw [List.length_append, length_oracleTurns hrd Cy.cl _ h2.1] at h1
      omega
    · have hts' : ts ∈ coreVisitSites (𝕎𝕂 x).inProgram (𝕎𝕂 x).outP Hd.carriesC (isLeafC Hd.leafL)
          (CoreVisit.armCR (𝕎𝕂 x) (EvenProg.rowCoreVisit (𝕎𝕂 x) Cy.vr) Cy.cl Cy.U).row.node
          (Cy.t + Cy.cl.tokens.length)
          (CoreVisit.armCR (𝕎𝕂 x) (EvenProg.rowCoreVisit (𝕎𝕂 x) Cy.vr) Cy.cl Cy.U).row.ρ := by
        have hy' := Cy.hy
        rw [hy'] at hts
        exact hts
      obtain ⟨p, hp, hroot, -, -⟩ := coreVisitSites_reached (Ev := Cy.Ev) (nC := Cy.nC)
        (p₀ := (CoreVisit.armCR (𝕎𝕂 x) (EvenProg.rowCoreVisit (𝕎𝕂 x) Cy.vr) Cy.cl Cy.U, Cy.t + Cy.cl.tokens.length,
          Cy.β)) rfl hts'
      have hw := coreReached_of_at (𝕎𝕂 x) Cy.Ev Hd.leafL Cy.nC Hd.carriesC hp
      have hlenY : ∀ a, (Cy.vr.y a).length ≤ nVars (.comp Cy.cl Cy.U) := fun a => by
        rw [← Cy.hn]
        exact routeVisit_y_length_le C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op
          hop couponOutL carries island arity RW harity x Cy.hv.row_visits a
      have hfit := routeCore_fits C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
        couponOutL carries island arity RW harity x Cy.hv.row_visits Cy.hn hw
      rcases hk with h0 | h1
      · have hl := (Cy.hkind p hp).1 (by rw [hroot]; exact h0)
        obtain ⟨dsc', hdsc', -, hlab⟩ := Cy.HP.hposLeaf p.1 p.2.1 p.2.2 hp hl
        rw [hroot] at hdsc'
        have e : dsc' = liftDesc (y.1, ts.1, Hd.shapeAt ts.1 ts.2.1) := Option.some.inj (hdsc'.symm.trans hpos)
        subst e
        obtain ⟨k, m, hξ, hlen⟩ := Cy.HS.hshapeLeaf p.1 p.2.1 p.2.2 hp hl
        rw [hroot] at hξ
        rw [hroot, hξ] at hlab
        refine Or.inl <| RouteCoreLabelCover.leaf Cy.hv Cy.hn hw hlenY k m (k - turnLen (RW x).wp p.1.row.node)
          (fun a ha => ?_) (fun a ha => (hlen a ha).1) (fun a ha => (hlen a ha).2) hlab
        have h1 := (hlen a ha).1
        rw [List.length_append, length_oracleTurns hrd _ _ (hfit a ha)] at h1
        omega
      · obtain ⟨f₁, g₁, hwn, hloc, htok⟩ := (Cy.hkind p hp).2 (by rw [hroot]; exact h1)
        obtain ⟨dsc', hdsc', -, hlab⟩ := Cy.HP.hposLocal p.1 p.2.1 p.2.2 f₁ g₁ hp hwn hloc
        rw [htok, hroot] at hdsc'
        have e : dsc' = liftDesc (y.1, ts.1, Hd.shapeAt ts.1 ts.2.1) := Option.some.inj (hdsc'.symm.trans hpos)
        subst e
        obtain ⟨k, hξ, hlen⟩ := Cy.HS.hshapeLocal p.1 p.2.1 p.2.2 f₁ g₁ hp hwn hloc
        rw [htok, hroot] at hξ
        rw [htok, hroot, hξ] at hlab
        have hfit' := hfit
        refine Or.inl <| RouteCoreLabelCover.local Cy.hv Cy.hn hw hlenY hwn k (k - turnLen (RW x).wp f₁)
          (fun a ha => ?_)
          hlen hlab
        have h2 := hlen a ha
        have h3 := hfit' a ha
        rw [hwn] at h3
        rw [List.length_append, length_oracleTurns hrd _ _ h3.1] at h2
        omega
  · obtain ⟨j, φ, hφ, hlab | hlab⟩ := Hd.hstrip dsc hs
    · exact Or.inl (RouteCoreLabelCover.strip j φ hφ hlab)
    · exact Or.inr ⟨j, φ, hφ, hlab⟩

variable (hcount : ∀ x, 0 < (C.datum f conj).readerCount x)
  (hτ : SlotTwist (routeLiftedU C f conj s C₀) A act readers hreaders τ)
  (hΦall : ∀ x, (C.datum f conj).letterSort x ∈ Φ) (hτΦ : ∀ t x, (τ t x).1 ∈ Φ ↔ x.1 ∈ Φ)
  (hΦslot : ∀ y : Σ s, Fin ((C.datum f conj).slots s), y.1 ∈ Φ) (hpos : ∀ a, 0 < readers a)
  (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = (C₀.datum f conj).signature.input k →
    (couponOutL ρ k g tu).letters = (C₀.datum f conj).signature.output k) (hact1 : ∀ t, act t 1 = 1)

end CoreCover

end SymPlGH.Record.Direct
