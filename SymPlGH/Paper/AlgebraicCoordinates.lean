module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeAlgebraicReading

/-!
# Algebraic coordinates of a finitely generated family

Signed coordinates of a family read its wires as words of *sites*: a site of type `t` is the matrix
algebra on a space of dimension `spin t` whose basis vectors have parities, and maps between words
are matrices in the matrix units (`SiteMatrix`), with the graded exchange of two sites (`siteSwap`),
the product and unit of a site, the Kronecker product and the conjugate transpose.

Fix finitely many generators (`GradedGenerators`): wires, maps and bounded vectors of a family, each
given in such coordinates by a complex matrix between two words of sites. The diagrams they generate
(`Diagram`) are read by the operations above (`Diagram.read`). If every inner product
`Tr(ω(d)^* ω(d'))` of two parallel diagrams is an algebraic number (as it is when the closed
diagrams of the family are scalars of a number field), then the coordinates can be replaced by
coordinates with entries in one number field `L'`, closed under complex conjugation and containing
any given number field `L`, with the same Gram matrices on every space of parallel diagrams, hence
the same linear relations among diagrams (`exists_algebraicCoordinates`). The field depends only on
the finite list of generators, so it is fixed before any vector is chosen.

The proof is that of Theorem 13.32: the readings are polynomials with algebraic
coefficients in the entries of the generators and their conjugates (`Diagram.algPolyMat_read`), so an
algebraic point keeps every polynomial identity of the complex one (`AlgebraicReading.exists_algebraic_gram`),
and finitely many algebraic numbers lie in one number field closed under conjugation
(`RecordDatum.WholeLifts.exists_conjField`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.AlgebraicCoordinates

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteAlphabet SiteMatrix WordSiteIdx siteKron siteAdj siteSwap
  siteMul siteUnit)
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.AlgebraicReading
open scoped Matrix

variable {S : SiteAlphabet}

/-- **Finitely many generators in signed coordinates**: for each index `k` of a finite set, a
complex matrix from the word of sites `src k` to the word of sites `tgt k`. -/
structure GradedGenerators (S : SiteAlphabet) where
  idx : Type
  [fintype : Fintype idx]
  src : idx → List (Fin S.types)
  tgt : idx → List (Fin S.types)
  value : ∀ k, SiteMatrix ℂ S (src k) (tgt k)

attribute [instance] GradedGenerators.fintype

variable (G : GradedGenerators S)

/-- **The diagrams generated** by the generators: identities, the product, unit and graded exchange
of sites, the generators, composites, juxtapositions and adjoints. -/
inductive Diagram : List (Fin S.types) → List (Fin S.types) → Type
  | id (U : List (Fin S.types)) : Diagram U U
  | mul (a : Fin S.types) : Diagram [a, a] [a]
  | unit (a : Fin S.types) : Diagram [] [a]
  | symm (a c : Fin S.types) : Diagram [a, c] [c, a]
  | gen (k : G.idx) : Diagram (G.src k) (G.tgt k)
  | comp {U V X : List (Fin S.types)} : Diagram V X → Diagram U V → Diagram U X
  | tensor {U V U' V' : List (Fin S.types)} : Diagram U V → Diagram U' V' →
    Diagram (U ++ U') (V ++ V')
  | adj {U V : List (Fin S.types)} : Diagram U V → Diagram V U

variable {G}

/-- **The reading of a diagram** over a field `K` with a conjugation `cj`, at values `wv` of the
generators. -/
def Diagram.read {K : Type} [Field K] (cj : K →+* K)
    (wv : ∀ k, SiteMatrix K S (G.src k) (G.tgt k)) :
    ∀ {U V : List (Fin S.types)}, Diagram G U V → SiteMatrix K S U V
  | _, _, .id _ => 1
  | _, _, .mul a => siteMul (S := S) a
  | _, _, .unit a => siteUnit (S := S) a
  | _, _, .symm a c => siteSwap (S := S) a c
  | _, _, .gen k => wv k
  | _, _, .comp g f => Diagram.read cj wv g * Diagram.read cj wv f
  | _, _, .tensor f g => siteKron (Diagram.read cj wv f) (Diagram.read cj wv g)
  | _, _, .adj f => siteAdj cj (Diagram.read cj wv f)

/-- The complex reading of a diagram in the given coordinates. -/
def Diagram.omega {U V : List (Fin S.types)} (d : Diagram G U V) : SiteMatrix ℂ S U V :=
  d.read (starRingEnd ℂ) G.value

/-- **A ring map compatible with the conjugations carries the reading** to the reading at the mapped
values. -/
theorem Diagram.map_read {K K' : Type} [Field K] [Field K'] (j : K →+* K') {cj : K →+* K}
    {cj' : K' →+* K'}
    (hj : ∀ x, j (cj x) = cj' (j x)) (wv : ∀ k, SiteMatrix K S (G.src k) (G.tgt k)) :
    ∀ {U V : List (Fin S.types)} (d : Diagram G U V),
      (d.read cj wv).map j = d.read cj' (fun k => (wv k).map j)
  | _, _, .id _ => Matrix.map_one _ (map_zero j) (map_one j)
  | _, _, .mul a => siteMul_map (S := S) j a
  | _, _, .unit a => siteUnit_map (S := S) j a
  | _, _, .symm a c => siteSwap_map (S := S) j a c
  | _, _, .gen _ => rfl
  | _, _, .comp g f => by
    show (g.read cj wv * f.read cj wv).map j = g.read cj' (fun k => (wv k).map j) *
      f.read cj' (fun k => (wv k).map j)
    rw [Matrix.map_mul, Diagram.map_read j hj wv g, Diagram.map_read j hj wv f]
  | _, _, .tensor f g => by
    show (siteKron (f.read cj wv) (g.read cj wv)).map j =
      siteKron (f.read cj' (fun k => (wv k).map j)) (g.read cj' (fun k => (wv k).map j))
    rw [siteKron_map, Diagram.map_read j hj wv f, Diagram.map_read j hj wv g]
  | _, _, .adj f => by
    show (siteAdj cj (f.read cj wv)).map j = siteAdj cj' (f.read cj' (fun k => (wv k).map j))
    rw [siteAdj_map j hj, Diagram.map_read j hj wv f]

/-- **The complex reading is a polynomial in the entries of the generators** and their conjugates,
with algebraic coefficients. -/
theorem Diagram.algPolyMat_read {σ : Type} (gen : (σ → ℂ) → ∀ k, SiteMatrix ℂ S (G.src k) (G.tgt k))
    (hgen : ∀ k, AlgPolyMat fun w => gen w k) :
    ∀ {U V : List (Fin S.types)} (d : Diagram G U V), AlgPolyMat fun w =>
      d.read (starRingEnd ℂ) (gen w)
  | _, _, .id _ => algPolyMat_one
  | _, _, .mul a => algPolyMat_siteMul (S := S) a
  | _, _, .unit a => algPolyMat_siteUnit (S := S) a
  | _, _, .symm a c => algPolyMat_siteSwap (S := S) a c
  | _, _, .gen k => hgen k
  | _, _, .comp g f => (Diagram.algPolyMat_read gen hgen g).mul (Diagram.algPolyMat_read gen hgen f)
  | _, _, .tensor f g => (Diagram.algPolyMat_read gen hgen f).siteKron
    (Diagram.algPolyMat_read gen hgen g)
  | _, _, .adj f => (Diagram.algPolyMat_read gen hgen f).siteAdj

variable (G)

/-- The entries of the generators. -/
abbrev Entries : Type := Σ k : G.idx, WordSiteIdx S (G.tgt k) × WordSiteIdx S (G.src k)

/-- The generators with given entries. -/
def ofEntries {K : Type} (w : Entries G → K) : ∀ k, SiteMatrix K S (G.src k) (G.tgt k) :=
  fun k => Matrix.of fun y x => w ⟨k, y, x⟩

/-- The entries of the given generators. -/
def entries : Entries G → ℂ := fun i => G.value i.1 i.2.1 i.2.2

theorem algPolyMat_ofEntries (k : G.idx) : AlgPolyMat fun w => ofEntries G w k :=
  fun y x => algPoly_entry (σ := Entries G) ⟨k, y, x⟩

variable {G}

/-- **Algebraic coordinates of a finitely generated family** (a step of 15.21): if every inner
product `Tr(ω(d)^* ω(d'))` of two parallel diagrams of the generators is algebraic, there are a
number field `L'` with a complex embedding, containing the number field `L` (`ι`) and closed under
complex conjugation (`conj'`), and values `wv` of the generators with entries in `L'`, such that the
diagrams read at `wv` have the same Gram matrices as in the given coordinates, on every space of
parallel diagrams, and so the same linear relations. -/
theorem exists_algebraicCoordinates (L : ExactFieldPresentation)
    (hgram : ∀ (U V : List (Fin S.types)) (d d' : Diagram G U V),
      IsAlgebraic ℚ (((d.omega)ᴴ * d'.omega).trace)) :
    ∃ (L' : ExactFieldPresentation) (ι : L.K →+* L'.K) (conj' : L'.K →+* L'.K)
      (wv : ∀ k, SiteMatrix L'.K S (G.src k) (G.tgt k)),
      (∀ c, L'.complexEmbedding (ι c) = L.complexEmbedding c) ∧
      (∀ c, L'.complexEmbedding (conj' c) = starRingEnd ℂ (L'.complexEmbedding c)) ∧
      (∀ (U V : List (Fin S.types)) (d d' : Diagram G U V),
        (((d.read conj' wv).map L'.complexEmbedding)ᴴ * (d'.read conj' wv).map
          L'.complexEmbedding).trace =
          ((d.omega)ᴴ * d'.omega).trace) ∧
      ∀ (U V : List (Fin S.types)) (s : Finset (Diagram G U V)) (c : Diagram G U V → ℂ),
        ∑ d ∈ s, c d • d.omega = 0 ↔ ∑ d ∈ s,
          c d • (d.read conj' wv).map L'.complexEmbedding = 0 := by
  classical
  let T := Σ _ : List (Fin S.types), List (Fin S.types)
  let F : ∀ t : T, Diagram G t.1 t.2 → (Entries G → ℂ) → SiteMatrix ℂ S t.1 t.2 :=
    fun t d w => d.read (starRingEnd ℂ) (ofEntries G w)
  have hF : ∀ t d, AlgPolyMat (F t d) := fun t d =>
    Diagram.algPolyMat_read _ (algPolyMat_ofEntries G) d
  obtain ⟨w, hw, hgw, -⟩ := exists_algebraic_gram (entries G) (fun t : T => WordSiteIdx S t.2)
    (fun t : T => WordSiteIdx S t.1) (fun t => Diagram G t.1 t.2) F hF
    (fun t d d' => ((d.omega)ᴴ * d'.omega).trace) (fun t d d' => hgram t.1 t.2 d d')
      (fun t d d' => rfl)
  obtain ⟨L', ι, conj', lift, hι, hconj, hlift⟩ :=
    SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts.exists_conjField L w hw
  let wv : ∀ k, SiteMatrix L'.K S (G.src k) (G.tgt k) := ofEntries G lift
  have hread : ∀ {U V : List (Fin S.types)} (d : Diagram G U V),
      (d.read conj' wv).map L'.complexEmbedding = d.read (starRingEnd ℂ) (ofEntries G w) := by
    intro U V d
    rw [Diagram.map_read L'.complexEmbedding hconj wv d]
    congr 1
    funext k
    ext y x
    exact hlift ⟨k, y, x⟩
  have hgram' : ∀ (U V : List (Fin S.types)) (d d' : Diagram G U V),
      (((d.read conj' wv).map L'.complexEmbedding)ᴴ * (d'.read conj' wv).map
        L'.complexEmbedding).trace =
        ((d.omega)ᴴ * d'.omega).trace := by
    intro U V d d'
    rw [hread d, hread d']
    exact hgw ⟨U, V⟩ d d'
  refine ⟨L', ι, conj', wv, hι, hconj, hgram', fun U V s c => ?_⟩
  exact sum_smul_eq_zero_iff_of_gram s _ _ one_ne_zero
    (fun d _ d' _ => by rw [hgram' U V d d', one_mul]) c

end SymPlGH.Paper.AlgebraicCoordinates
