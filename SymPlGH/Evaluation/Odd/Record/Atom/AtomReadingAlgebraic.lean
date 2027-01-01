module

public import SymPlGH.Evaluation.Odd.Record.Atom.AtomGaugeDiagrams
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeAlgebraicReading
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeDictTable
public import SymPlGH.Evaluation.Odd.Record.LetterAtomReadings
public import SymPlGH.Evaluation.Odd.Record.ComplexEmbeddingAlgebraic

@[expose] public section

attribute [local simp] Function.swap

/-!
# Readings with algebraic coordinates on the normalized projection states

Lemma 15.24 (the realisation with algebraic entries: one algebraic point keeping the
Gram values of the finitely many generated diagrams, and the unitary comparison of two fibres),
Lemma 15.23 (the homogeneous representative of each nonzero pure ray is a column of the rank-one density in that
realisation, with algebraic coordinates), Lemma 15.16.

* `WholeLifts.AtomReading.ReadsAlgebraicWithin`: a reading at an atom reads every normalized projection state on a
  word of pieces within a bound with algebraic coordinates.
* `WholeLifts.AtomReading.Laws.sum_eq_zero_of_omega`: a lawful reading is faithful on combinations of neutral maps
  at its atom indexed by any finite set.
* `WholeLifts.normProjGens`: the generators of the neutral category whose further generators are the normalized
  projection states within the bound, with the values of a reading; finitely many under the finite type of the
  physical frame.
* `WholeLifts.AtomReading.Laws.exists_gauge_readsAlgebraicWithin`: some gauge of the sites carries a lawful reading to
  one reading the normalized projection states within the bound with algebraic coordinates. The diagrams of the
  generators have the same relations at the atom as their readings (faithfulness), and their Gram values are the
  readings of closed neutral maps, scalars of the record field; so one algebraic reading of the diagrams exists over a
  number field (`exists_algebraicReadings`), and a gauge carries the reading onto its complex image on the span of the
  diagrams (`exists_siteGauge_of_gens`), which contains the normalized projection states.
* `WholeLifts.exists_atomReadings_readsAlgebraicWithin`: below an atom of the scalars passing the letters of a set,
  inside the incidences of the types of the pieces, the atoms carry lawful readings with one parity reading the
  normalized projection states within the bound with algebraic coordinates.
* `WholeLifts.exists_atomReadings_readsAlgebraicWithin_le`: the same below any corner under such an atom, inside the
  incidences of the types at the corner; the corner need not pass the letters, since the parities are fixed by the
  loop scalars, which are constant below the atom.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix)
open RecordDatum

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws} {q : ℕ}
  {CL : RecordCodeLegs R laws q} {X : LegGens R q} {p : ℕ} {base : Fin p → Fin R.letters}
  {rd : R.PieceReaders base}

variable (CL X) in
/-- **A reading reads the normalized projection states within a bound algebraically** (Section 15):
every normalized projection state at the atom, on every word of pieces of length at most `bound`, is read with
algebraic coordinates. -/
def AtomReading.ReadsAlgebraicWithin (Ch : W.LocalCharts rd) (bound : ℕ) {sp : Fin p → ℕ}
    {par : Fin p → ℕ → ZMod 2} {e : W.Atom} (ρ : W.AtomReading Ch.ty sp par e) : Prop :=
  ∀ (M : List (Fin p)), M.length ≤ bound → ∀ x : R.OMap [] (W.wword (M.map Ch.ty)), W.NormProj CL X Ch e M x →
    ∀ i j, IsAlgebraic ℚ (ρ.omega [] M (cplx x) i j)

/-- A combination indexed by a finite set, regrouped along the values of the indexing map. -/
private theorem sum_smul_regroup {ι α M : Type*} [DecidableEq α] [AddCommMonoid M] [Module ℂ M] (s : Finset ι)
    (f : ι → α) (c : ι → ℂ) (g : α → M) :
    ∑ i ∈ s, c i • g (f i) = ∑ y ∈ s.image f, (∑ i ∈ s with f i = y, c i) • g y := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := s.image f) (fun i hi => Finset.mem_image_of_mem f hi)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.mp hi).2]

/-- **A lawful reading is faithful on finite combinations of neutral maps at its atom**, indexed by any finite set. -/
theorem AtomReading.Laws.sum_eq_zero_of_omega {ty : Fin p → W.T} {sp : Fin p → ℕ} {par : Fin p → ℕ → ZMod 2}
    {e : W.Atom} {ρ : W.AtomReading ty sp par e} (hρ : ρ.Laws) {U V : List (Fin p)} {ι : Type*} (s : Finset ι)
    (f : ι → R.OMap (W.wword (U.map ty)) (W.wword (V.map ty))) (c : ι → ℂ) (hf : ∀ i ∈ s, W.NeutralAt e (f i))
    (h : ∑ i ∈ s, c i • ρ.omega U V (cplx (f i)) = 0) : ∑ i ∈ s, c i • cplx (f i) = 0 := by
  classical
  rw [sum_smul_regroup s f c (fun y => cplx y)]
  rw [sum_smul_regroup s f c (fun y => ρ.omega U V (cplx y))] at h
  refine hρ.omega_faithful (s.image f) (fun y => ∑ i ∈ s with f i = y, c i) (fun y hy => ?_) h
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
  exact hf i hi

variable (CL X) in
/-- **The generators of the normalized projection states within a bound**: the pieces with the types of the charts,
spin dimensions `sp` and parities `par`; one further generator from the empty word for every normalized projection
state at `e` on a word within the bound, with its reading by `ρ` as value. -/
def normProjGens (Ch : W.LocalCharts rd) (sp : Fin p → ℕ) (par : Fin p → ℕ → ZMod 2) (e : W.Atom) (bound : ℕ)
    (ρ : W.AtomReading Ch.ty sp par e) : W.Gens where
  pieces := p
  ty := Ch.ty
  spin := sp
  parity := par
  idx := Σ M : {M : List (Fin p) // M.length ≤ bound},
    {x : R.OMap [] (W.wword (M.1.map Ch.ty)) // W.NormProj CL X Ch e M.1 x}
  src _ := []
  tgt k := k.1.1
  val k := k.2.1
  wval k := ρ.omega [] k.1.1 (cplx (ocut R e.1 k.2.1))

variable {Ch : W.LocalCharts rd}

/-- **Some gauge reads the span of the diagrams algebraically** (Lemma 15.24 and Section 13): for finitely
many further generators, neutral, with the values of a lawful reading `ρ` at an atom, when the field splits the scalar
algebra, some gauge of the sites carries `ρ` to a reading with algebraic coordinates on the span of the diagrams at the
atom. The diagrams have the same relations at the atom as their readings (faithfulness), and their Gram values are
the readings of closed neutral maps, scalars of the record field (`exists_algebraicReadings`,
`exists_siteGauge_of_gens`). -/
theorem AtomReading.Laws.exists_gauge_algebraic_of_gens (hW : W.Laws) (hsplit : W.Split) {G : W.Gens}
    [Fintype G.idx] (hG : G.Laws) {e : W.Atom} {ρ : W.AtomReading G.ty G.spin G.parity e} (hρ : ρ.Laws)
    (hwv : ∀ k, G.wval k = ρ.omega (G.src k) (G.tgt k) (cplx (ocut R e.1 (G.val k)))) :
    ∃ u : SiteGauge G.spin G.parity, ∀ (U V : List (Fin G.pieces))
      (f : R.OMap (W.wword (U.map G.ty)) (W.wword (V.map G.ty))), f ∈ genSpan G e.1 U V →
        ∀ i j, IsAlgebraic ℚ ((ρ.gauge u).omega U V (cplx f) i j) := by
  classical
  have hfun : G.wval = fun k => ρ.omega (G.src k) (G.tgt k) (cplx (ocut R e.1 (G.val k))) := funext hwv
  -- the fibre reading of a diagram is the reading of its physical map at the atom
  have hom : ∀ {U V : List (Fin G.pieces)} (d : Diag G U V), d.omega = ρ.omega U V (cplx (d.phys e.1)) := by
    intro U V d
    rw [Diag.omega_eq_omegaK, hρ.omega_phys hW hG d, hfun]
  have hsame : SameRelations (G := G) e.1 := by
    intro U V s c
    simp_rw [hom]
    constructor
    · intro h
      have h1 := congrArg (ρ.omega U V) h
      rw [map_sum, map_zero] at h1
      simpa only [map_smul] using h1
    · exact hρ.sum_eq_zero_of_omega s (fun d => d.phys e.1) c (fun d _ => neutralAt_phys_gens hW hG d)
  have hgram : ∀ (V : List (Fin G.pieces)) (d d' : Diag G [] V), IsAlgebraic ℚ (((d.omega)ᴴ * d'.omega).trace) := by
    intro V d d'
    have h1 : (d.omega)ᴴ * d'.omega = (Diag.comp (Diag.adj d) d').omega := rfl
    rw [h1, hom]
    let D : AtomDatum laws := ⟨W, hW, G.pieces, G.ty, e.1, e.2⟩
    have hN : D.At ((Diag.comp (Diag.adj d) d').phys e.1) := neutralAt_phys_gens hW hG _
    obtain ⟨c, hc⟩ := AtomDatum.neutral_nil_eq_smul (D := D) hsplit hN
    have hid : ρ.omega [] [] (cplx (D.idm [])) = 1 := hρ.omega_id []
    rw [hc, cplx_smul, map_smul, hid, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    exact (isAlgebraic_complexEmbedding_record L c).mul (isAlgebraic_natCast _)
  obtain ⟨L', ι, conj', wv, Ω, hι, hconj, hΩ, -, -⟩ :=
    exists_algebraicReadings (E := Unit) (fun _ => G) (fun _ => e.1) (fun _ => hsame) (fun _ => hgram)
  obtain ⟨u, hu⟩ := exists_siteGauge_of_gens hW hsplit hG e ρ hρ (wv ()) (Ω ()) (hΩ ()) hconj
    (conj'_ι_of laws hι hconj) hι
  refine ⟨u, fun U V f hf i j => ?_⟩
  have h2 : (ρ.gauge u).omega U V (cplx f) i j = ((Ω () U V f).map L'.complexEmbedding) i j :=
    congrFun (congrFun (hu U V f hf) i) j
  rw [h2, Matrix.map_apply]
  exact isAlgebraic_complexEmbedding_record L' _

/-- **Some gauge reads the normalized projection states within a bound algebraically** (Lemmas 15.23 and 15.24 and
Section 13): for a lawful reading `ρ` at an atom, when the field splits the scalar algebra and the physical
frame has finitely many rays, some gauge of the sites carries `ρ` to a reading of the normalized projection states
on the words within the bound with algebraic coordinates: they are finitely many (`normProj_finite`), and each is a
diagram of their generators (`normProjGens`). The gauged reading is lawful (`AtomReading.Laws.gauge`). -/
theorem AtomReading.Laws.exists_gauge_readsAlgebraicWithin {PF : PhysicalFrame R q} (C : PhysicalClosure PF laws CL)
    (top : TopWiring PF)
    (finite : ∀ (s t : Shape R.letters) (a : PF.Attach s) (b : PF.Attach t),
      (projectiveRay ℂ '' Set.range (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite)
    (hX : PhysicalGens PF X) (hW : W.Laws) (hsplit : W.Split) {sp : Fin p → ℕ} {par : Fin p → ℕ → ZMod 2}
    {e : W.Atom} {ρ : W.AtomReading Ch.ty sp par e} (hρ : ρ.Laws) (bound : ℕ) :
    ∃ u : SiteGauge sp par, (ρ.gauge u).ReadsAlgebraicWithin CL X Ch bound := by
  classical
  have : Finite {M : List (Fin p) // M.length ≤ bound} := (List.finite_length_le (Fin p) bound).to_subtype
  have : ∀ M : {M : List (Fin p) // M.length ≤ bound},
      Finite {x : R.OMap [] (W.wword (M.1.map Ch.ty)) // W.NormProj CL X Ch e M.1 x} :=
    fun M => (normProj_finite C top finite hX e M.1).to_subtype
  have : Finite (normProjGens CL X Ch sp par e bound ρ).idx :=
    inferInstanceAs (Finite (Σ M : {M : List (Fin p) // M.length ≤ bound},
      {x : R.OMap [] (W.wword (M.1.map Ch.ty)) // W.NormProj CL X Ch e M.1 x}))
  have : Fintype (normProjGens CL X Ch sp par e bound ρ).idx := Fintype.ofFinite _
  obtain ⟨u, hu⟩ := AtomReading.Laws.exists_gauge_algebraic_of_gens (G := normProjGens CL X Ch sp par e bound ρ)
    hW hsplit ⟨fun k => (NormProj.neutralAt k.2.2).1⟩ (ρ := ρ) hρ (fun _ => rfl)
  refine ⟨u, fun M hM x hx => hu [] M x ?_⟩
  have h := phys_mem_genSpan (G := normProjGens CL X Ch sp par e bound ρ) e.1
    (Diag.gen (show (normProjGens CL X Ch sp par e bound ρ).idx from ⟨⟨M, hM⟩, ⟨x, hx⟩⟩))
  have hx' : (Diag.gen (G := normProjGens CL X Ch sp par e bound ρ)
      (show (normProjGens CL X Ch sp par e bound ρ).idx from ⟨⟨M, hM⟩, ⟨x, hx⟩⟩)).phys e.1 = x :=
    ocut_of_mem_actDiag hx.1
  rwa [hx'] at h

/-- **A lawful reading reading the normalized projection states within a bound algebraically** at an atom inside the
incidences of the types of the pieces (Section 15), with the parities of the reading of
`exists_atomReading`. -/
theorem exists_atomReading_readsAlgebraicWithin {PF : PhysicalFrame R q} (C : PhysicalClosure PF laws CL)
    (top : TopWiring PF)
    (finite : ∀ (s t : Shape R.letters) (a : PF.Attach s) (b : PF.Attach t),
      (projectiveRay ℂ '' Set.range (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite)
    (hX : PhysicalGens PF X) (hW : W.Laws) (hsplit : W.Split) {sp : Fin p → ℕ} {par : Fin p → ℕ → ZMod 2}
    {e : W.Atom} {ρ : W.AtomReading Ch.ty sp par e} (hρ : ρ.Laws) (bound : ℕ) :
    ∃ ρ' : W.AtomReading Ch.ty sp par e, ρ'.Laws ∧ ρ'.ReadsAlgebraicWithin CL X Ch bound := by
  obtain ⟨u, hu⟩ := hρ.exists_gauge_readsAlgebraicWithin C top finite hX hW hsplit bound
  exact ⟨ρ.gauge u, hρ.gauge u, hu⟩

variable {ls : Set (Fin R.letters)}

/-- **Readings with one parity reading the normalized projection states algebraically at the atoms below an atom of
the scalars passing the letters** (Section 15): below an atom `c` of the
scalars of the whole lifts passing the letters of a set, inside the incidences of the types of the pieces, when the
field splits the scalar algebra and the physical frame has finitely many rays, there are parities such that every atom
below `c` carries a lawful reading with them, reading the normalized projection states on the words within the bound
with algebraic coordinates. The parities are those of a reading at one atom below `c`
(`exists_atomReading_belowOn`); each reading is gauged (`AtomReading.Laws.exists_gauge_readsAlgebraicWithin`). -/
theorem exists_atomReadings_readsAlgebraicWithin {PF : PhysicalFrame R q} (C : PhysicalClosure PF laws CL)
    (top : TopWiring PF)
    (finite : ∀ (s t : Shape R.letters) (a : PF.Attach s) (b : PF.Attach t),
      (projectiveRay ℂ '' Set.range (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite)
    (hX : PhysicalGens PF X) (hW : W.Laws) (hsplit : W.Split) {c : R.Reg → L.K}
    (hc : (W.scalarLetterAlgebra hW ls).IsAtom c) (hinc : ∀ a, R.prod c (W.inc (Ch.ty a)) = c) (bound : ℕ) :
    ∃ par : Fin p → ℕ → ZMod 2, ∀ i : {e : W.Atom // R.prod e.1 c = e.1},
      ∃ ρ : W.AtomReading Ch.ty (W.dim ∘ Ch.ty) par i.1, ρ.Laws ∧ ρ.ReadsAlgebraicWithin CL X Ch bound := by
  by_cases h : Nonempty {e : W.Atom // R.prod e.1 c = e.1}
  · obtain ⟨⟨e₀, he₀⟩⟩ := h
    have hinc₀ : ∀ a, R.prod e₀.1 (W.inc (Ch.ty a)) = e₀.1 := fun a => by
      rw [← he₀, R.prod_assoc laws, hinc a]
    obtain ⟨par, ρ₀, hρ₀⟩ := exists_atomReading hW hsplit Ch.ty (W.dim ∘ Ch.ty) rfl e₀ hinc₀
    refine ⟨par, fun i => ?_⟩
    obtain ⟨ρ, hρ⟩ := exists_atomReading_belowOn hW hsplit (scalar_of_mem_scalarLetterAlgebra hW)
      (mem_scalarLetterAlgebra hW) hc Ch.ty hinc he₀ ρ₀ hρ₀ i
    exact exists_atomReading_readsAlgebraicWithin C top finite hX hW hsplit hρ bound
  · exact ⟨fun _ _ => 0, fun i => (h ⟨i⟩).elim⟩

/-- **A reading with the parities of a reading atom at every atom below a corner under an atom of the scalars
passing the letters** (Section 15): for a corner `c` below an atom `c₀` of the scalars of the
whole lifts passing the letters of a set, inside the incidences of the types of the pieces at `c`, when the field
splits the scalar algebra, every atom below `c` carries a reading with the parities of a reading given at one of them.
The twists of a reading are square roots of the loop scalars, which are the same at all the atoms below `c₀`
(`WholeLifts.loop_smul_belowOn`), and its parities are fixed by its twists; the corner `c` itself need not pass any
letter. -/
theorem exists_atomReading_belowLe (hW : W.Laws) (hsplit : W.Split) {c₀ c : R.Reg → L.K}
    (hc₀ : (W.scalarLetterAlgebra hW ls).IsAtom c₀) (hcc₀ : R.prod c c₀ = c) (ty : Fin p → W.T)
    (hinc : ∀ a, R.prod c (W.inc (ty a)) = c) {par : Fin p → ℕ → ZMod 2} {e₀ : W.Atom}
    (he₀ : R.prod e₀.1 c = e₀.1) (ρ₀ : W.AtomReading ty (W.dim ∘ ty) par e₀) (hρ₀ : ρ₀.Laws)
    (i : {e : W.Atom // R.prod e.1 c = e.1}) :
    ∃ ρ : W.AtomReading ty (W.dim ∘ ty) par i.1, ρ.Laws := by
  have hbelow : ∀ e : W.Atom, R.prod e.1 c = e.1 → R.prod e.1 c₀ = e.1 := fun e he => by
    rw [← he, R.prod_assoc laws, hcc₀]
  have hinc' : ∀ a, R.prod i.1.1 (W.inc (ty a)) = i.1.1 := fun a => by
    rw [← i.2, R.prod_assoc laws, hinc a]
  obtain ⟨par', ρ, hρ⟩ := exists_atomReading hW hsplit ty (W.dim ∘ ty) rfl i.1 hinc'
  -- the twists agree, both squaring to the common loop scalar below `c₀`
  have htw : ∀ a, ρ.twist a = ρ₀.twist a := by
    intro a
    obtain ⟨μ, hμ⟩ := loop_smul_belowOn hW hsplit (scalar_of_mem_scalarLetterAlgebra hW)
      (mem_scalarLetterAlgebra hW) hc₀ (ty a)
    have hμi : ocut R i.1.1 (W.loop (ty a)) = μ • ocut R i.1.1 (oid laws []) := hμ ⟨i.1, hbelow i.1 i.2⟩
    have hμ₀ : ocut R e₀.1 (W.loop (ty a)) = μ • ocut R e₀.1 (oid laws []) := hμ ⟨e₀, hbelow e₀ he₀⟩
    have h1 := hρ.twist_sq a
    have h0 := hρ₀.twist_sq a
    rw [hμi] at h1
    rw [hμ₀] at h0
    have e1 : μ = (ρ.twist a : L.K) ^ 2 :=
      smul_left_injective L.K (VerificationInput.ocut_oid_nil_ne_zero (laws := laws) i.1.2.2.2.2.1) h1
    have e0 : μ = (ρ₀.twist a : L.K) ^ 2 :=
      smul_left_injective L.K (VerificationInput.ocut_oid_nil_ne_zero (laws := laws) e₀.2.2.2.2.1) h0
    have e2 : ((ρ.twist a ^ 2 : ℕ) : L.K) = ((ρ₀.twist a ^ 2 : ℕ) : L.K) := by
      rw [Nat.cast_pow, Nat.cast_pow, ← e1, ← e0]
    have e3 : ((ρ.twist a ^ 2 : ℕ) : ℂ) = ((ρ₀.twist a ^ 2 : ℕ) : ℂ) := by
      have h := congrArg L.complexEmbedding e2
      rwa [map_natCast, map_natCast] at h
    exact Nat.pow_left_injective two_ne_zero (Nat.cast_injective e3)
  have hpar : par' = par := by
    funext a j
    rw [hρ.parity_eq a j, hρ₀.parity_eq a j, htw a]
  subst hpar
  exact ⟨ρ, hρ⟩

/-- **Readings with one parity reading the normalized projection states algebraically at the atoms below a corner
under an atom of the scalars passing the letters** (Section 15): for a corner
`c` below an atom `c₀` of the scalars of the whole lifts passing the letters of a set, inside the incidences of the
types of the pieces at `c`, when the field splits the scalar algebra and the physical frame has finitely many rays,
there are parities such that every atom below `c` carries a lawful reading with them, reading the normalized
projection states on the words within the bound with algebraic coordinates (`exists_atomReading_belowLe`). The
corner `c` need not pass any letter, so a class corner of the readers qualifies. -/
theorem exists_atomReadings_readsAlgebraicWithin_le {PF : PhysicalFrame R q} (C : PhysicalClosure PF laws CL)
    (top : TopWiring PF)
    (finite : ∀ (s t : Shape R.letters) (a : PF.Attach s) (b : PF.Attach t),
      (projectiveRay ℂ '' Set.range (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite)
    (hX : PhysicalGens PF X) (hW : W.Laws) (hsplit : W.Split) {c₀ c : R.Reg → L.K}
    (hc₀ : (W.scalarLetterAlgebra hW ls).IsAtom c₀) (hcc₀ : R.prod c c₀ = c)
    (hinc : ∀ a, R.prod c (W.inc (Ch.ty a)) = c) (bound : ℕ) :
    ∃ par : Fin p → ℕ → ZMod 2, ∀ i : {e : W.Atom // R.prod e.1 c = e.1},
      ∃ ρ : W.AtomReading Ch.ty (W.dim ∘ Ch.ty) par i.1, ρ.Laws ∧ ρ.ReadsAlgebraicWithin CL X Ch bound := by
  by_cases h : Nonempty {e : W.Atom // R.prod e.1 c = e.1}
  · obtain ⟨⟨e₀, he₀⟩⟩ := h
    have hinc₀ : ∀ a, R.prod e₀.1 (W.inc (Ch.ty a)) = e₀.1 := fun a => by
      rw [← he₀, R.prod_assoc laws, hinc a]
    obtain ⟨par, ρ₀, hρ₀⟩ := exists_atomReading hW hsplit Ch.ty (W.dim ∘ Ch.ty) rfl e₀ hinc₀
    refine ⟨par, fun i => ?_⟩
    obtain ⟨ρ, hρ⟩ := exists_atomReading_belowLe hW hsplit hc₀ hcc₀ Ch.ty hinc he₀ ρ₀ hρ₀ i
    exact exists_atomReading_readsAlgebraicWithin C top finite hX hW hsplit hρ bound
  · exact ⟨fun _ _ => 0, fun i => (h ⟨i⟩).elim⟩

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
