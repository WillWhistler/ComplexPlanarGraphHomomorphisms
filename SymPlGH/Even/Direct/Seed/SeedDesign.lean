module

public import SymPlGH.Even.Direct.Seed.SeedBoardBridge
public import SymPlGH.Even.Direct.Seed.SeedSelector
public import SymPlGH.Even.Direct.MacroReplay
public import SymPlGH.Problem.BlackFace.BlackFacePublicExteriorSites
public import SymPlGH.Statement.FieldListProductProgram
public import SymPlGH.Statement.FieldInverseProgram

/-!
# The seed program of the direct replay

Lemmas 14.23 and 14.34, with Lemma 14.13: the seed program reads the
site rows, the field marks, the rotation and pairing tables and the checkerboard bits of the
input (`seedInputProgram`), writes the records of the seed vertices with their normalized states
(`boardCoreProgram` with the selector `stateProgram` of Lemma 14.13) and the seed state from them
(`seedStateProgram`), with the empty ledger (`seedProgramOf`, `seedProgramOf_run`). The outside
factor of Lemma 14.34 is the inverse of `∏_v c_v λ_v⁻¹ · ∏_e κ_e` (`factorProgramOf`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.TwoSorted SymPlGH.Record SymPlGH.Record.Direct.SeedMap SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured SymPlGH.NativeOwner SymPlGH.Record.Direct.SeedKit PlanarCounting.Statement SymPlGH.Core SymPlGH.UnitEquation

noncomputable section

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

/-! ### Reading the input -/

/-- The ordinary plane graph of a fielded input. -/
def ordinaryGraphProgram :
    Program (FieldedInput D.presentation) PlaneGraphInput (fieldedInputBits D.presentation)
      SymPlGH.GHStatement.publicInputBits.toFinEncoding :=
  (Program.ofPolytime publicInputBits SymPlGH.GHStatement.publicInputBits.toFinEncoding
    PlaneInput.toOrdinaryInput PlaneInput.toOrdinaryBitized_polytime).comp (fieldedGraphProgram D.presentation)

/-- The site rows, marks, tables and checkerboard bits of a fielded input. -/
def seedReadProgram :
    Program (FieldedInput D.presentation) ((List (List ℕ) × (List (List ℕ) × List (List ℕ))) × ((List ℕ × List ℕ) × List Bool))
      (fieldedInputBits D.presentation) boardInBits :=
  let record := fieldedCanonicalRecordProgram D.presentation
  let marks := (projectSecond (SymPlGH.Bridge.bitizedEncoding encodePlaneInput encodePlaneInput_injective) (prodBitEncoding rowsBits rowsBits)).comp record
  let rows := publicSiteDartRowsProgram.comp (ordinaryGraphProgram (D := D))
  let tables := publicExteriorMapTablesProgram.comp (ordinaryGraphProgram (D := D))
  let bits := (projectSecond rowBits bitsBits).comp (numberedExteriorSiteDataProgram.comp tables)
  (rows.fanout marks).fanout (tables.fanout bits)

/-- The input reader on the connected inputs. -/
def seedInputProgram : Program (Input D) ((List (List ℕ) × (List (List ℕ) × List (List ℕ))) × ((List ℕ × List ℕ) × List Bool))
    (InputBits D) boardInBits :=
  (((seedReadProgram (D := D)).restrictInput).restrictInput.restrictInput).restrictInput

/-- Running the seed input program returns the site rows of the seed graph. -/
theorem seedInputProgram_run (x : Input D) :
    (seedInputProgram (D := D)).run x =
      ((List.ofFn fun v : Fin (seedGraph x).toOrdinaryInput.val.vertices =>
          (publicSiteDartRow (seedGraph x).toOrdinaryInput v).map Fin.val,
        (List.ofFn fun i => (x.val.val.val.val.leftMarks i).map Fin.val,
          List.ofFn fun i => (x.val.val.val.val.rightMarks i).map Fin.val)),
        ((numericSuccessorTable (board D x).rotation,numericSuccessorTable (board D x).pairing),
          List.ofFn (computedCheckerboardBit (board D x)))) := by
  change (seedReadProgram (D := D)).run x.val.val.val.val = _
  simp only [seedReadProgram,Program.fanout_run,Program.comp_run,fieldedCanonicalRecordProgram_run,projectSecond_run,
    ordinaryGraphProgram,publicSiteDartRowsProgram_exact,
    publicExteriorMapTablesProgram_exact,numberedExteriorSiteDataProgram_exact,FieldedInput.publicRecord]
  rfl

/-! ### The seed program and the outside factor -/

section Programs

variable {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K') {ι : D.presentation.field.K →+* K'}
  {block : ℕ → ℕ → D.presentation.field.K} {field : Bool → ℕ → ℕ → D.presentation.field.K}
  (E : EntranceCoupons T ι block field) (fieldsOf : Bool → List (ℕ → D.presentation.field.K))
  (legal : Bool → List ℕ → ℕ → Prop) (rootOrder : ℕ) (hVS : E.VertexStates fieldsOf legal)

/-- The normalized state of a site (for Lemma 14.13): the state chosen at its key. -/
def seedStateOf (x : Input D) (v : PublicExteriorSite (seedGraph x)) : ℕ :=
  (keyState E fieldsOf legal rootOrder hVS (vertexKey fieldsOf rootOrder E.N (shoreSide v) (siteMarkList x v)
    (siteBlacks x v).length)).1

/-- The recorded scalar `λ_v` of a site (for Lemma 14.13). -/
def seedScaleOf (x : Input D) (v : PublicExteriorSite (seedGraph x)) : D.presentation.field.K :=
  (keyState E fieldsOf legal rootOrder hVS (vertexKey fieldsOf rootOrder E.N (shoreSide v) (siteMarkList x v)
    (siteBlacks x v).length)).2

/-- **The seed program** (for Lemma 14.13): the seed state of the input with the empty ledger. -/
def seedProgramOf (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) :
    Program (Input D) (DirectState MacroState G k) (InputBits D) (directStateBits macroStateBits G k) :=
  ((seedStateProgram T E).comp ((boardCoreProgram (stateProgram E fieldsOf legal rootOrder hVS)).comp
    (seedInputProgram (D := D)))).fanout (constant (InputBits D) (scalarLedgerBits G k) 1)

/-- The marks of a site lie among the fields of its shore. -/
def MarksBounded : Prop :=
  ∀ (x : Input D) (v : PublicExteriorSite (seedGraph x)), ∀ j ∈ siteMarkList x v, j < (fieldsOf (shoreSide v)).length

/-- Every site is a legal placement. -/
def SitesLegal : Prop :=
  ∀ (x : Input D) (v : PublicExteriorSite (seedGraph x)), legal (shoreSide v) (siteMarkList x v) (siteBlacks x v).length

/-- The field values are `0` or roots of unity of order dividing `rootOrder`. -/
def FieldRoots : Prop :=
  ∀ s, ∀ j < (fieldsOf s).length, ∀ a, a < T.q →
    ((fieldsOf s).getD j fun _ => 0) a = 0 ∨ ((fieldsOf s).getD j fun _ => 0) a ^ rootOrder = 1

/-- The seed state of a site is a field below the field count with its grade. -/
theorem seedStateOf_spec (roots : FieldRoots T fieldsOf rootOrder) (hlegal : SitesLegal (D := D) legal)
    (bound : MarksBounded (D := D) fieldsOf) (x : Input D) (v : PublicExteriorSite (seedGraph x)) :
    seedStateOf T E fieldsOf legal rootOrder hVS x v < E.fieldCount (shoreSide v) ∧
      E.grade (shoreSide v) (seedStateOf T E fieldsOf legal rootOrder hVS x v) = gradeOf E.N (siteBlacks x v).length ∧
      seedScaleOf T E fieldsOf legal rootOrder hVS x v ≠ 0 ∧
      ∀ a, a < T.q → ((siteMarkList x v).map fun k => ((fieldsOf (shoreSide v)).getD k fun _ => 0) a).prod =
        seedScaleOf T E fieldsOf legal rootOrder hVS x v * field (shoreSide v) (seedStateOf T E fieldsOf legal rootOrder hVS x v) a :=
  keyState_spec E fieldsOf legal rootOrder hVS roots _ _ _ (hlegal x v) (bound x v)

/-- **The seed program writes the seed state** of the input with the empty ledger. -/
theorem seedProgramOf_run (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) (hT : 0 < rootOrder)
    (roots : FieldRoots T fieldsOf rootOrder) (hlegal : SitesLegal (D := D) legal) (bound : MarksBounded (D := D) fieldsOf)
    (x : Input D) (well : (board D x).WellFormed) :
    (seedProgramOf T E fieldsOf legal rootOrder hVS G k).run x =
      ((seedPlanOf x well seedName (seedStateOf T E fieldsOf legal rootOrder hVS x)).state T E seedName,1) := by
  simp only [seedProgramOf,Program.fanout_run,Program.comp_run,seedInputProgram_run,boardCoreProgram_run,constant_run]
  have core := boardCore_seed x well fun s mk m => (stateProgram E fieldsOf legal rootOrder hVS).run (s,mk,m)
  dsimp only at core
  rw [core]
  have hst : (fun v => (stateProgram E fieldsOf legal rootOrder hVS).run (shoreSide v,siteMarkList x v,(siteBlacks x v).length)) =
      seedStateOf T E fieldsOf legal rootOrder hVS x := funext fun v => stateProgram_run E fieldsOf legal rootOrder hVS hT _ _ _
  rw [hst,seedStateProgram_run T E]
  intro v hv
  obtain ⟨u,rfl⟩ := mem_seedPlanOf_verts seedName x well _ hv
  exact (seedStateOf_spec T E fieldsOf legal rootOrder hVS roots hlegal bound x u).1

/-- The edge factor `κ` of the black dart `b` (Lemmas 14.3 and 14.21): `q⁻¹` on `E_+`, `e` on `E_-`. -/
def kappaOf (b : ℕ) : D.presentation.field.K := if b % 2 = 1 then (q : D.presentation.field.K)⁻¹ else E.econst

/-- The encoding of the field of the datum as the field of the record. -/
def fieldBits (d : ℕ) : BitEncoding D.presentation.field.K := (Base D d).bitEncoding

/-- Inversion in the field of the datum. -/
def fieldInverse (d : ℕ) : Program D.presentation.field.K D.presentation.field.K (fieldBits (D := D) d)
    (fieldBits (D := D) d) :=
  (Base D d).inverseProgram

/-- Running the program `fieldInverse d` on `v` returns `v⁻¹`. -/
theorem fieldInverse_run (d : ℕ) (v : D.presentation.field.K) : (fieldInverse (D := D) d).run v = v⁻¹ :=
  (Base D d).inverseProgram_run v

/-- Products of lists in the field of the datum. -/
def fieldProduct (d : ℕ) : Program (List D.presentation.field.K) D.presentation.field.K
    (listBitEncoding (fieldBits (D := D) d)) (fieldBits (D := D) d) :=
  (Base D d).fieldListProduct

/-- Running the program `fieldProduct d` on `l` returns `l.prod`. -/
theorem fieldProduct_run (d : ℕ) (l : List D.presentation.field.K) : (fieldProduct (D := D) d).run l = l.prod :=
  (Base D d).fieldListProduct_run l

/-- The factor `c_v λ_v⁻¹` of a site, from its shore, marks and black darts. -/
def siteConstProgram (d : ℕ) : Program (Bool × List ℕ × List ℕ) D.presentation.field.K siteBits (fieldBits (D := D) d) :=
  let s := projectFirst boolBitEncoding (prodBitEncoding rowBits rowBits)
  let marks := (projectFirst rowBits rowBits).comp (projectSecond boolBitEncoding (prodBitEncoding rowBits rowBits))
  let bl := (projectSecond rowBits rowBits).comp (projectSecond boolBitEncoding (prodBitEncoding rowBits rowBits))
  (constProgram E fieldsOf legal rootOrder hVS (fieldBits (D := D) d)).comp
    (s.fanout (marks.fanout ((lengthFramedList natBitEncoding).comp bl)))

/-- Under `hT`, running the program `siteConstProgram T E fieldsOf legal rootOrder hVS d` on
`(s,mk,bl)` returns the value of `E.vconst` given in the statement. -/
theorem siteConstProgram_run (d : ℕ) (hT : 0 < rootOrder) (s : Bool) (mk bl : List ℕ) :
    (siteConstProgram T E fieldsOf legal rootOrder hVS d).run (s,mk,bl) =
      E.vconst s (keyState E fieldsOf legal rootOrder hVS (vertexKey fieldsOf rootOrder E.N s mk bl.length)).1 *
        ((keyState E fieldsOf legal rootOrder hVS (vertexKey fieldsOf rootOrder E.N s mk bl.length)).2)⁻¹ :=
  constProgram_run E fieldsOf legal rootOrder hVS _ hT s mk bl.length

/-- The edge factor by the parity of the black dart. -/
def kappaChoice (t : Bool) : D.presentation.field.K := if t then (q : D.presentation.field.K)⁻¹ else E.econst

/-- The edge factor of a black dart. -/
def kappaProgram (d : ℕ) : Program ℕ D.presentation.field.K natBitEncoding (fieldBits (D := D) d) :=
  boolChoice (fieldBits (D := D) d) (kappaChoice T E) parity

/-- The kappa program computes `kappaOf`. -/
theorem kappaProgram_fun (d : ℕ) : (kappaProgram T E d).run = kappaOf T E := by
  funext b
  refine (boolChoice_run (fieldBits (D := D) d) (kappaChoice T E) parity b).trans ?_
  rw [parity_run]
  unfold kappaChoice kappaOf
  by_cases h : b % 2 = 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true h)),ite_eq_left_of_eq_true _ _ (eq_true h)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using h)),ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- The edge factors of the black darts of a site. -/
def siteKappasProgram (d : ℕ) : Program (Bool × List ℕ × List ℕ) (List D.presentation.field.K) siteBits
    (listBitEncoding (fieldBits (D := D) d)) :=
  (mapFramedList (kappaProgram T E d)).comp
    ((projectSecond rowBits rowBits).comp (projectSecond boolBitEncoding (prodBitEncoding rowBits rowBits)))

/-- The site kappas program maps `kappaOf` over the sites. -/
theorem siteKappasProgram_fun (d : ℕ) :
    (siteKappasProgram T E d).run = fun t => t.2.2.map (kappaOf T E) := by
  funext t
  simp only [siteKappasProgram,Program.comp_run,projectSecond_run]
  exact (mapFramedList_run (kappaProgram T E d) t.2.2).trans
    (congrArg (fun f => List.map f t.2.2) (kappaProgram_fun T E d))

/-- The outside factor from the sites. -/
def factorFromSites (d : ℕ) : Program (List (Bool × List ℕ × List ℕ)) D.presentation.field.K (listBitEncoding siteBits)
    (fieldBits (D := D) d) :=
  let consts := mapFramedList (siteConstProgram T E fieldsOf legal rootOrder hVS d)
  let kappas := flatMapList (siteKappasProgram T E d)
  (fieldInverse d).comp ((fieldProduct d).comp (appendBoth consts kappas))

/-- Running the factor program on the sites returns the product of their site constants. -/
theorem factorFromSites_run (d : ℕ) (sites : List (Bool × List ℕ × List ℕ)) :
    (factorFromSites T E fieldsOf legal rootOrder hVS d).run sites =
      ((sites.map (siteConstProgram T E fieldsOf legal rootOrder hVS d).run).prod *
        ((sites.flatMap fun t => t.2.2).map (kappaOf T E)).prod)⁻¹ := by
  simp only [factorFromSites,Program.comp_run,appendBoth_run,mapFramedList_run,flatMapList_run,fieldInverse_run,
    fieldProduct_run,List.prod_append,siteKappasProgram_fun]
  rw [List.map_flatMap]

/-- **The outside factor** of Lemma 14.34: the inverse of `∏_v c_v λ_v⁻¹ · ∏_b κ_b`. -/
def factorProgramOf (d : ℕ) : Program (Input D) D.presentation.field.K (InputBits D) (fieldBits (D := D) d) :=
  (factorFromSites T E fieldsOf legal rootOrder hVS d).comp (sitesProgram.comp (seedInputProgram (D := D)))

/-- The constant `∏_v c_v λ_v⁻¹ · ∏_b κ_b` of the seed of an input (Lemmas 14.3 and 14.34). -/
def seedConst (x : Input D) : D.presentation.field.K :=
  ((seedSites x).map fun v => E.vconst (shoreSide v) (seedStateOf T E fieldsOf legal rootOrder hVS x v) *
      (seedScaleOf T E fieldsOf legal rootOrder hVS x v)⁻¹).prod *
    (((seedSites x).flatMap (siteBlacks x)).map (kappaOf T E)).prod

/-- Under `hT`, running the program `factorProgramOf T E fieldsOf legal rootOrder hVS d` on `x`
returns `(seedConst T E fieldsOf legal rootOrder hVS x)⁻¹`. -/
theorem factorProgramOf_run (d : ℕ) (hT : 0 < rootOrder) (x : Input D) :
    (factorProgramOf T E fieldsOf legal rootOrder hVS d).run x = (seedConst T E fieldsOf legal rootOrder hVS x)⁻¹ := by
  rw [factorProgramOf,Program.comp_run,Program.comp_run,seedInputProgram_run,sitesProgram_run,sitesOf_eq,
    factorFromSites_run,List.map_map,List.flatMap_map]
  have consts : ((seedSites x).map ((siteConstProgram T E fieldsOf legal rootOrder hVS d).run ∘
      fun v => (shoreSide v,siteMarkList x v,siteBlacks x v))) =
      (seedSites x).map fun v => E.vconst (shoreSide v) (seedStateOf T E fieldsOf legal rootOrder hVS x v) *
        (seedScaleOf T E fieldsOf legal rootOrder hVS x v)⁻¹ :=
    List.map_congr_left fun v _ => siteConstProgram_run T E fieldsOf legal rootOrder hVS d hT _ _ _
  rw [consts,seedConst]

end Programs

end

end SymPlGH.Record.Direct
