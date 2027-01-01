module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberRealizesIdx
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomRealizationData
public import SymPlGH.Evaluation.Odd.Record.NormProjCostate

@[expose] public section

attribute [local simp] Function.swap

/-!
# The phase data and the realization condition at the member of an atom

Lemmas 15.17, 15.23 and 15.24 (with the site factorization and the spanning vectors) and Theorem 15.22.

At the member of an atom `e` of the whole lifts, with further generators `Γ` on the pieces read at `e` as their values
in the field of the block coefficients:

* `WholeLifts.genDiagramSystem`: the diagrams of `Γ` read at `e`, with zero, are a diagram system at the member: they
  lie in the span of the diagrams, so in the actual maps; they are closed under the operations, contain the cut
  structure maps, lie on finitely many rays when the diagrams do, and their fibre entries lie in the field of the
  block coefficients (`AtomReading.omega_phys_mem_subfield`);
* `WholeLifts.exists_atomPhaseData`: on a set of diagram blocks containing the blocks of the inputs at nonzero
  densities, the phase field, coordinates and collection of `PhaseComp.exists_phaseSpinors_on`, the realization data
  on the span of the diagrams of `Γ` through the same embedding (`WholeLifts.atomRealizationData`), and the phase data
  at block indices with the realization condition (`PhaseComp.realizesIdxAt`), the conjugation of
  the phase data reading the conjugation of
  the record field and being an involution.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (RawProductPair rawProductPairBits)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordDatum.WholeLifts

variable {W : R.WholeLifts laws} {S : VerShared R laws} {rd₀ : R.PieceReaders S.base} {Ch : W.LocalCharts rd₀}
  {c₀ : R.Reg → L.K}

variable (S Ch c₀) in
/-- **The diagrams of the generators read at an atom as a diagram system at its member**
(Section 15): zero and the readings at `e` of the diagrams of `Γ`, when these lie on finitely many rays between
every two words and the generators are read at `e` as their values, in the field of the block coefficients. -/
def genDiagramSystem (hW : W.Laws) (hsplit : W.Split) (e : W.Atom) (he : R.prod e.1 c₀ = e.1)
    (ρ : W.AtomReading Ch.ty S.spin S.parity e) (hρ : ρ.Laws) (Γ : GenData Ch) (hΓ : Γ.gens.Laws)
    (hfin : ∀ U V : List (Fin S.pieces),
      (projectiveRay ℂ '' (cplx '' Set.range (Diag.phys (G := Γ.gens) e.1 (U := U) (V := V)))).Finite)
    (hgen : ∀ k, ρ.omega (Γ.src k) (Γ.tgt k) (cplx ((Diag.gen (G := Γ.gens) k).phys e.1)) = Γ.wval k)
    (hF : ∀ k y x, Γ.wval k y x ∈ blockScalarField L S.blockCoeff) :
    (atomMember S Ch c₀ hW hsplit e he ρ hρ).DiagramSystem where
  dg U V := insert 0 (Set.range (Diag.phys (G := Γ.gens) e.1 (U := U) (V := V)))
  dg_actual f hf := genSpan_le_neutralAtSpan hW Γ hΓ e _ _ (by
    rcases hf with rfl | ⟨d, rfl⟩
    · exact Submodule.zero_mem _
    · exact phys_mem_genSpan e.1 d)
  dg_comp f g hf hg := by
    rcases hf with rfl | ⟨d, rfl⟩
    · exact Or.inl ((ocompL laws g).map_zero)
    rcases hg with rfl | ⟨d', rfl⟩
    · exact Or.inl ((LinearMap.congr_fun (map_zero (ocompL laws)) _).trans (LinearMap.zero_apply _))
    · exact Or.inr ⟨Diag.comp d' d, rfl⟩
  dg_tensor f g hf hg := by
    rcases hf with rfl | ⟨d, rfl⟩
    · left
      rw [← otensorL_apply, map_zero, LinearMap.zero_apply, ocast_zero]
    rcases hg with rfl | ⟨d', rfl⟩
    · exact Or.inl ((congrArg (ocast R _ _) ((otensorL laws _).map_zero)).trans (ocast_zero _ _))
    · exact Or.inr ⟨Diag.tensor d d', rfl⟩
  dg_adj f hf := by
    rcases hf with rfl | ⟨d, rfl⟩
    · exact Or.inl (oadj_zero laws)
    · exact Or.inr ⟨Diag.adj d, rfl⟩
  dg_id U := Or.inr ⟨Diag.id (G := Γ.gens) U, rfl⟩
  dg_mul a := Or.inr ⟨Diag.mul (G := Γ.gens) a, rfl⟩
  dg_unit a := Or.inr ⟨Diag.unit (G := Γ.gens) a, rfl⟩
  dg_symm a c := Or.inr ⟨Diag.symm (G := Γ.gens) a c, rfl⟩
  dg_finiteType U V := by
    rw [Set.image_insert_eq, Set.image_insert_eq]
    exact (hfin U V).insert _
  dg_omega U V f hf y x := by
    rcases hf with rfl | ⟨d, rfl⟩
    · rw [cplx_zero, map_zero]
      exact (blockScalarField L S.blockCoeff).zero_mem
    · exact AtomReading.omega_phys_mem_subfield hW hΓ hρ hgen _
        (fun _ hz => blockScalarField_conj (R := R) laws.conj_embedding S.blockCoeff hz) hF d y x

/-- **The phase data with the spanning vectors at the member of an atom** (Lemmas 15.23 and 15.24):
from the diagram system of the generators read at the atom, a set `B` of its diagram blocks, a table of pieces
with its slot law, block indices whose blocks fit the words, a domain over whose words the read words lie, a program
printing the pair at the indices on the domain, and on a set of inputs of the domain whose indices are those of the
member the block densities with witnesses in the span of the diagrams of `Γ`, the blocks of nonzero densities lying
in `B`: phase data on the domain, the spanning vectors at the member with these inputs, the site of each piece being
the piece, and the conjugation of the phase data reading that of the record field and being an involution. -/
theorem exists_atomPhaseData (hW : W.Laws) (hsplit : W.Split) (e : W.Atom) (he : R.prod e.1 c₀ = e.1)
    (ρ : W.AtomReading Ch.ty S.spin S.parity e) (hρ : ρ.Laws) (Γ : GenData Ch) (hΓ : Γ.gens.Laws)
    (hfin : ∀ U V : List (Fin S.pieces),
      (projectiveRay ℂ '' (cplx '' Set.range (Diag.phys (G := Γ.gens) e.1 (U := U) (V := V)))).Finite)
    (hgen : ∀ k, ρ.omega (Γ.src k) (Γ.tgt k) (cplx ((Diag.gen (G := Γ.gens) k).phys e.1)) = Γ.wval k)
    (hF : ∀ k y x, Γ.wval k y x ∈ blockScalarField L S.blockCoeff) (ha : S.BlockCoeffAlgebraic)
    (B : Fin S.blockCount → Prop)
    (hB : ∀ k, B k → (atomMember S Ch c₀ hW hsplit e he ρ hρ).DiagramBlock
      (genDiagramSystem S Ch c₀ hW hsplit e he ρ hρ Γ hΓ hfin hgen hF) k)
    (pa : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin S.pieces)
    (pa_slot : ∀ a ∈ Set.range S.base, ∀ i, (S.slotOf (pa a (some i)) : ℕ) = i.val) (Jx Jcx : S.InputIdxFn)
    (hfit : S.BlocksFitIdxAt pa Jx Jcx) (dom : ShapedInput R → Prop)
    (hbase : ∀ x, dom x → (S.pieceWordAt pa x).map S.base = x.word)
    (ov : ∀ {d : ℕ} (_code : R.Perms ↪ Fin d),
      Program (List ExprToken × List (Fin d)) (RawProductPair S.pieceAlphabet S.blockCount)
        (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d)))
        (rawProductPairBits S.pieceAlphabet S.blockCount))
    (hov : ∀ {d : ℕ} (code : R.Perms ↪ Fin d), (∀ a, R.readerCount a ≤ d) →
      ∀ x : ShapedInput R, dom x → x.gate → ∀ z : Fin (Expr.arity x.expr) → Fin d,
        Expr.decode code x.expr (List.ofFn z) = some (x.labels, []) →
          (ov code).run (x.expr.tokens, List.ofFn z) = S.pairOfIdxAt pa Jx Jcx x)
    (Jt : S.TreeIndexFn) (Jc : S.CapIndexFn) (inputs : ShapedInput R → Prop) (inputs_dom : ∀ x, inputs x → dom x)
    (hJx : ∀ x, inputs x → Jx x = Jt (S.pieceWordAt pa x) x.tree x.treeLabels)
    (hJcx : ∀ x, inputs x → Jcx x = Jc (S.pieceWordAt pa x) x.caps x.capLabels)
    (hT : ∀ x (hx : inputs x), (atomMember S Ch c₀ hW hsplit e he ρ hρ).DensityAtBlocksAt
      (fun U => SetLike.coe (genSpan Γ.gens e.1 [] U))
      (S.pieceWordAt pa x) (hbase x (inputs_dom x hx)) x.tree x.treeLabels
      (S.blocksIdx Jt (S.pieceWordAt pa x) x.tree x.treeLabels))
    (hC : ∀ x (hx : inputs x), (atomMember S Ch c₀ hW hsplit e he ρ hρ).DensityAtBlocksCapAt
      (fun U => SetLike.coe (genSpan Γ.gens e.1 [] U))
      (S.pieceWordAt pa x) (hbase x (inputs_dom x hx)) x.caps x.capLabels
      (S.capBlocksIdx Jc (S.pieceWordAt pa x) x.caps x.capLabels))
    (hBT : ∀ x (hx : inputs x), (atomMember S Ch c₀ hW hsplit e he ρ hρ).stateDensity (S.pieceWordAt pa x)
        (ocast R rfl (hbase x (inputs_dom x hx)).symm (termOf R laws x.tree x.treeLabels)) ≠ 0 →
      ∀ b ∈ S.blocksIdx Jt (S.pieceWordAt pa x) x.tree x.treeLabels, B b.1)
    (hBC : ∀ x (hx : inputs x), (atomMember S Ch c₀ hW hsplit e he ρ hρ).costateDensity (S.pieceWordAt pa x)
        (ocast R (hbase x (inputs_dom x hx)).symm rfl (termOf R laws x.caps x.capLabels)) ≠ 0 →
      ∀ b ∈ S.capBlocksIdx Jc (S.pieceWordAt pa x) x.caps x.capLabels, B b.1)
    {d : ℕ} (code : R.Perms ↪ Fin d) :
    ∃ (P : PhaseRecipe R laws)
      (Rl : (atomMember S Ch c₀ hW hsplit e he ρ hρ).Realizes P
        (R.recordTreeEncodingV laws P code code.injective R.slotAct))
      (piece : Fin P.sites.types → Fin S.pieces),
      P.dom = dom ∧ (∀ c : L.K, P.conj' (P.ι (R.conj c)) = P.ι c) ∧ (∀ c, P.conj' (P.conj' c) = c) ∧
        (∀ a, piece (Rl.siteOf a) = a) ∧ ∀ x, inputs x → Rl.inputs x := by
  classical
  obtain ⟨L', ι, conj', coeff, collection, hsp, j, hinj, hι, hconj, hfield, hcoeff⟩ :=
    PhaseComp.exists_phaseSpinors_on _ (genDiagramSystem S Ch c₀ hW hsplit e he ρ hρ Γ hΓ hfin hgen hF) ha B hB
  let P := PhaseComp.phaseRecipeIdxAt (atomMember S Ch c₀ hW hsplit e he ρ hρ) pa Jx Jcx hfit L' ι conj' coeff
    collection hsp dom hbase
  have halg : ∀ {U U' : List (Fin S.pieces)} (d : Diag Γ.gens U U') y x,
      (atomMember S Ch c₀ hW hsplit e he ρ hρ).omega U U' (cplx (d.phys e.1)) y x ∈ j.range := fun d y x =>
    RingHom.mem_range.mpr (hfield
      ((genDiagramSystem S Ch c₀ hW hsplit e he ρ hρ Γ hΓ hfin hgen hF).dg_omega _ _ (d.phys e.1)
        (Set.mem_insert_of_mem _ ⟨d, rfl⟩) y x))
  let D := atomRealizationData S Ch c₀ hW hsplit e he ρ hρ Γ hΓ P j hinj hι hconj halg
  refine ⟨P, PhaseComp.realizesIdxAt pa_slot ov hov D Jt Jc inputs inputs_dom hJx hJcx hT hC
      (fun x hx h0 b hb l => hcoeff b.1 (hBT x hx h0 b hb) l) (fun x hx h0 b hb l => hcoeff b.1 (hBC x hx h0 b hb) l)
      code, id, rfl, fun c => hinj ?_, fun c => hinj ?_, fun _ => rfl, fun _ h => h⟩
  · show j (conj' (ι (R.conj c))) = j (ι c)
    rw [hconj, hι, hι, laws.conj_embedding, starRingEnd_apply, _root_.star_star]
  · exact (hconj _).trans ((congrArg Star.star (hconj _)).trans (_root_.star_star _))

variable (S Ch c₀) in
/-- **The block densities at the member of an atom on a domain** (Lemmas 15.23 and 15.24): a table of pieces
with its slot law, block indices whose blocks fit the words, the read words over the words of the domain, a program
printing the pair at the indices on the domain, and at the gated read inputs of the domain, whose indices are those of
the member, the block densities with witnesses in the span of the diagrams of `Γ`, the blocks of nonzero densities
lying in `B`. -/
structure AtomDensityData (hW : W.Laws) (hsplit : W.Split) (e : W.Atom) (he : R.prod e.1 c₀ = e.1)
    (ρ : W.AtomReading Ch.ty S.spin S.parity e) (hρ : ρ.Laws) (Γ : GenData Ch) (dom : ShapedInput R → Prop)
    (B : Fin S.blockCount → Prop) where
  pa : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin S.pieces
  pa_slot : ∀ a ∈ Set.range S.base, ∀ i, (S.slotOf (pa a (some i)) : ℕ) = i.val
  Jx : S.InputIdxFn
  Jcx : S.InputIdxFn
  hfit : S.BlocksFitIdxAt pa Jx Jcx
  hbase : ∀ x, dom x → (S.pieceWordAt pa x).map S.base = x.word
  ov : ∀ {d : ℕ} (_code : R.Perms ↪ Fin d),
    Program (List ExprToken × List (Fin d)) (RawProductPair S.pieceAlphabet S.blockCount)
      (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d)))
      (rawProductPairBits S.pieceAlphabet S.blockCount)
  hov : ∀ {d : ℕ} (code : R.Perms ↪ Fin d), (∀ a, R.readerCount a ≤ d) →
    ∀ x : ShapedInput R, dom x → x.gate → ∀ z : Fin (Expr.arity x.expr) → Fin d,
      Expr.decode code x.expr (List.ofFn z) = some (x.labels, []) →
        (ov code).run (x.expr.tokens, List.ofFn z) = S.pairOfIdxAt pa Jx Jcx x
  Jt : S.TreeIndexFn
  Jc : S.CapIndexFn
  hJx : ∀ x, dom x → x.gate → x.IsRead → Jx x = Jt (S.pieceWordAt pa x) x.tree x.treeLabels
  hJcx : ∀ x, dom x → x.gate → x.IsRead → Jcx x = Jc (S.pieceWordAt pa x) x.caps x.capLabels
  hT : ∀ x (hd : dom x), x.gate → x.IsRead → (atomMember S Ch c₀ hW hsplit e he ρ hρ).DensityAtBlocksAt
    (fun U => SetLike.coe (genSpan Γ.gens e.1 [] U)) (S.pieceWordAt pa x) (hbase x hd) x.tree x.treeLabels
    (S.blocksIdx Jt (S.pieceWordAt pa x) x.tree x.treeLabels)
  hC : ∀ x (hd : dom x), x.gate → x.IsRead → (atomMember S Ch c₀ hW hsplit e he ρ hρ).DensityAtBlocksCapAt
    (fun U => SetLike.coe (genSpan Γ.gens e.1 [] U)) (S.pieceWordAt pa x) (hbase x hd) x.caps x.capLabels
    (S.capBlocksIdx Jc (S.pieceWordAt pa x) x.caps x.capLabels)
  hBT : ∀ x (hd : dom x), x.gate → x.IsRead → (atomMember S Ch c₀ hW hsplit e he ρ hρ).stateDensity
      (S.pieceWordAt pa x) (ocast R rfl (hbase x hd).symm (termOf R laws x.tree x.treeLabels)) ≠ 0 →
    ∀ b ∈ S.blocksIdx Jt (S.pieceWordAt pa x) x.tree x.treeLabels, B b.1
  hBC : ∀ x (hd : dom x), x.gate → x.IsRead → (atomMember S Ch c₀ hW hsplit e he ρ hρ).costateDensity
      (S.pieceWordAt pa x) (ocast R (hbase x hd).symm rfl (termOf R laws x.caps x.capLabels)) ≠ 0 →
    ∀ b ∈ S.capBlocksIdx Jc (S.pieceWordAt pa x) x.caps x.capLabels, B b.1

/-- **The phase data with the realization condition at the member of an atom from its block densities on a domain**
(`exists_atomPhaseData`): the inputs are the gated read inputs of the domain satisfying a further condition. -/
theorem exists_atomPhaseData_of_density (hW : W.Laws) (hsplit : W.Split) (e : W.Atom) (he : R.prod e.1 c₀ = e.1)
    (ρ : W.AtomReading Ch.ty S.spin S.parity e) (hρ : ρ.Laws) (Γ : GenData Ch) (hΓ : Γ.gens.Laws)
    (hfin : ∀ U V : List (Fin S.pieces),
      (projectiveRay ℂ '' (cplx '' Set.range (Diag.phys (G := Γ.gens) e.1 (U := U) (V := V)))).Finite)
    (hgen : ∀ k, ρ.omega (Γ.src k) (Γ.tgt k) (cplx ((Diag.gen (G := Γ.gens) k).phys e.1)) = Γ.wval k)
    (hF : ∀ k y x, Γ.wval k y x ∈ blockScalarField L S.blockCoeff) (ha : S.BlockCoeffAlgebraic)
    {dom : ShapedInput R → Prop} {B : Fin S.blockCount → Prop}
    (hB : ∀ k, B k → (atomMember S Ch c₀ hW hsplit e he ρ hρ).DiagramBlock
      (genDiagramSystem S Ch c₀ hW hsplit e he ρ hρ Γ hΓ hfin hgen hF) k)
    (A : AtomDensityData S Ch c₀ hW hsplit e he ρ hρ Γ dom B) (extra : ShapedInput R → Prop)
    {d : ℕ} (code : R.Perms ↪ Fin d) :
    ∃ (P : PhaseRecipe R laws)
      (Rl : (atomMember S Ch c₀ hW hsplit e he ρ hρ).Realizes P
        (R.recordTreeEncodingV laws P code code.injective R.slotAct))
      (piece : Fin P.sites.types → Fin S.pieces),
      P.dom = dom ∧ (∀ c : L.K, P.conj' (P.ι (R.conj c)) = P.ι c) ∧ (∀ c, P.conj' (P.conj' c) = c) ∧
        (∀ a, piece (Rl.siteOf a) = a) ∧ ∀ x, x.gate → x.IsRead → dom x → extra x → Rl.inputs x := by
  obtain ⟨P, Rl, piece, h1, h2, h3, h4, h5⟩ := exists_atomPhaseData hW hsplit e he ρ hρ Γ hΓ hfin hgen hF ha B hB
    A.pa A.pa_slot A.Jx A.Jcx A.hfit dom A.hbase A.ov A.hov A.Jt A.Jc
    (fun x => x.gate ∧ x.IsRead ∧ dom x ∧ extra x) (fun _ hx => by exact hx.2.2.1)
    (fun x hx => A.hJx x hx.2.2.1 hx.1 hx.2.1) (fun x hx => A.hJcx x hx.2.2.1 hx.1 hx.2.1)
    (fun x hx => A.hT x hx.2.2.1 hx.1 hx.2.1) (fun x hx => A.hC x hx.2.2.1 hx.1 hx.2.1)
    (fun x hx => A.hBT x hx.2.2.1 hx.1 hx.2.1) (fun x hx => A.hBC x hx.2.2.1 hx.1 hx.2.1) code
  exact ⟨P, Rl, piece, h1, h2, h3, h4, fun x hg hr hd hx => h5 x ⟨hg, hr, hd, hx⟩⟩

/-! ### The generators of a table of stored blocks at an atom -/

section Table

open SymPlGH.TwoSorted SymPlGH.Decision.Spaces

variable {q : ℕ} {CL : RecordCodeLegs R laws q} {X : LegGens R q}
  {ρT : ∀ e : W.Atom, W.AtomReading Ch.ty S.spin S.parity e} {bound : ℕ} {F : W.Atom → Prop}

/-- The graded density of the zero spinor is zero. -/
theorem spinorDensity_zero {p : ℕ} {spin : Fin p → ℕ} {parity : Fin p → ℕ → ZMod 2} (U : List (Fin p)) :
    spinorDensity (parity := parity) U (fun _ : WordIdx spin U => (0 : ℂ)) = 0 := by
  cases U with
  | nil => ext y x; simp [spinorDensity]
  | cons a U => ext y x; simp [spinorDensity]

namespace StoredTable

variable (T : W.StoredTable CL X Ch S.spin (fun _ => S.parity) ρT bound F)

/-- **The blocks of the shared data stored at an atom** (Section 15): the blocks of zero coefficients and those whose
word and coefficients are those of a stored block of the table at the atom. -/
def AtBlock (e : W.Atom) (k : Fin S.blockCount) : Prop :=
  (∀ l, S.blockCoeff k l = 0) ∨
    ∃ b : Fin T.count, T.member b = e ∧ S.blockSites k = T.sites b ∧ ∀ l, S.blockCoeff k l = T.coeff b l

/-- **The generators of the stored blocks at an atom are read at it as their values** (Lemma 15.17). -/
theorem omega_gen_genDataAt (hW : W.Laws) (hρT : ∀ e, F e → (ρT e).Laws) (e : W.Atom) (k : (T.genDataAt e).idx) :
    (ρT e).omega ((T.genDataAt e).src k) ((T.genDataAt e).tgt k)
      (cplx ((Diag.gen (G := (T.genDataAt e).gens) k).phys e.1)) = (T.genDataAt e).wval k :=
  T.omega_ocut_state hW hρT e k

open Classical in
/-- **The values of the generators of the stored blocks lie in the field of the block coefficients**, when the
coefficients of every stored block at the atom are those of a block of the shared data. -/
theorem wval_genDataAt_mem (e : W.Atom)
    (hTS : ∀ b, T.member b = e → ∃ k, ∀ l, S.blockCoeff k l = T.coeff b l) (k : (T.genDataAt e).idx) (y x) :
    (T.genDataAt e).wval k y x ∈ blockScalarField L S.blockCoeff := by
  show (if T.member k = e then spinorDensity (T.sites k) (fun s : WordIdx S.spin (T.sites k) =>
    T.coeff k (wordIdxNats s)) else 0) y x ∈ _
  split_ifs with h
  · obtain ⟨k', hk'⟩ := hTS k h
    exact spinorDensity_mem _ (fun _ hz => blockScalarField_conj (R := R) laws.conj_embedding S.blockCoeff hz) _
      (fun s => hk' (wordIdxNats s) ▸ blockCoeff_mem S.blockCoeff k' _) y x
  · exact (blockScalarField L S.blockCoeff).zero_mem

/-- **The readings at an atom of the diagrams of the stored blocks lie on finitely many rays**
(Lemma 17.24 and Theorem 15.22):
the cut states and their costates are actual neutral diagrams (`StoredTable.ocut_state_mem_actDiag`,
`StoredTable.oadj_ocut_state_mem_actDiag`), so `rays_finite_diag_phys` applies. -/
theorem rays_finite_genDataAt {PF : PhysicalFrame R q} (C : PhysicalClosure PF laws CL) (top : TopWiring PF)
    (finite : ∀ (s t : Shape R.letters) (a : PF.Attach s) (b : PF.Attach t),
      (projectiveRay ℂ '' Set.range (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite)
    (hX : PhysicalGens PF X) {p' : ℕ} {base' : Fin p' → Fin R.letters} {rd' : R.PieceReaders base'}
    {Ch' : W.LocalCharts rd'} (hA : W.Actual CL X Ch') (hW : W.Laws) (hρT : ∀ e, F e → (ρT e).Laws) (e : W.Atom)
    (U V : List (Fin S.pieces)) :
    (projectiveRay ℂ '' (cplx '' Set.range (Diag.phys (G := (T.genDataAt e).gens) e.1 (U := U) (V := V)))).Finite :=
  rays_finite_diag_phys C top finite hX hA hW (T.genDataAt_laws e) e
    (fun k => ⟨T.ocut_state_mem_actDiag e k, T.oadj_ocut_state_mem_actDiag hA hW hρT e k⟩) U V

/-- **The blocks stored at an atom are diagram blocks** of the diagram system of the stored blocks at its member
(Section 15): a block of zero coefficients is the zero diagram, a block stored at the atom is the reading of its
generator. -/
theorem diagramBlock_of_atBlock (hW : W.Laws) (hsplit : W.Split) (e : W.Atom) (he : R.prod e.1 c₀ = e.1)
    (heF : F e) (hρT : ∀ e, F e → (ρT e).Laws)
    (hfin : ∀ U V : List (Fin S.pieces),
      (projectiveRay ℂ '' (cplx '' Set.range (Diag.phys (G := (T.genDataAt e).gens) e.1 (U := U) (V := V)))).Finite)
    (hTS : ∀ b, T.member b = e → ∃ k, ∀ l, S.blockCoeff k l = T.coeff b l) (k : Fin S.blockCount)
    (hk : T.AtBlock e k) :
    (atomMember S Ch c₀ hW hsplit e he (ρT e) (hρT e heF)).DiagramBlock
      (genDiagramSystem S Ch c₀ hW hsplit e he (ρT e) (hρT e heF) (T.genDataAt e) (T.genDataAt_laws e) hfin
        (T.omega_gen_genDataAt hW hρT e) (T.wval_genDataAt_mem e hTS)) k := by
  intro _
  rcases hk with hz | ⟨b, hbe, hs, hc⟩
  · refine ⟨0, Set.mem_insert _ _, 1, one_ne_zero, (blockScalarField L S.blockCoeff).one_mem, ?_⟩
    have h0 : (fun s : WordIdx S.spin (S.blockSites k) => S.blockCoeff k (wordIdxNats s)) = fun _ => 0 :=
      funext fun s => hz _
    erw [cplx_zero, map_zero]
    rw [h0, spinorDensity_zero, smul_zero]
  · have hc' : (fun s : WordIdx S.spin (S.blockSites k) => S.blockCoeff k (wordIdxNats s)) =
        fun s => T.coeff b (wordIdxNats s) := funext fun s => hc _
    rw [hc']
    revert hc'
    rw [hs]
    intro _
    refine ⟨(Diag.gen (G := (T.genDataAt e).gens) b).phys e.1, Set.mem_insert_of_mem _ ⟨_, rfl⟩, 1, one_ne_zero,
      (blockScalarField L S.blockCoeff).one_mem, ?_⟩
    rw [one_smul]
    exact (T.omega_gen_genDataAt hW hρT e b).trans (ite_eq_left hbe)

end StoredTable

/-- **The phase data with the spanning vectors at the member of an atom from a table of stored blocks**
(Lemmas 15.23 and 15.24): `exists_atomPhaseData_of_density` with the generators of the stored blocks at
the atom (`StoredTable.genDataAt`), on finitely many rays by the physical frame, and the blocks stored at the atom as
the diagram blocks, when the coefficients of every stored block at the atom are those of a block of the shared data. -/
theorem exists_atomPhaseData_table {PF : PhysicalFrame R q} (C : PhysicalClosure PF laws CL) (top : TopWiring PF)
    (finite : ∀ (s t : Shape R.letters) (a : PF.Attach s) (b : PF.Attach t),
      (projectiveRay ℂ '' Set.range (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite)
    (hX : PhysicalGens PF X) {p' : ℕ} {base' : Fin p' → Fin R.letters} {rd' : R.PieceReaders base'}
    {Ch' : W.LocalCharts rd'} (hA : W.Actual CL X Ch') (hW : W.Laws) (hsplit : W.Split)
    (T : W.StoredTable CL X Ch S.spin (fun _ => S.parity) ρT bound F) (hρT : ∀ e, F e → (ρT e).Laws)
    (e : W.Atom) (he : R.prod e.1 c₀ = e.1) (heF : F e)
    (hTS : ∀ b, T.member b = e → ∃ k, ∀ l, S.blockCoeff k l = T.coeff b l) (ha : S.BlockCoeffAlgebraic)
    {dom : ShapedInput R → Prop}
    (A : AtomDensityData S Ch c₀ hW hsplit e he (ρT e) (hρT e heF) (T.genDataAt e) dom (T.AtBlock e))
    (extra : ShapedInput R → Prop) {d : ℕ} (code : R.Perms ↪ Fin d) :
    ∃ (P : PhaseRecipe R laws)
      (Rl : (atomMember S Ch c₀ hW hsplit e he (ρT e) (hρT e heF)).Realizes P
        (R.recordTreeEncodingV laws P code code.injective R.slotAct))
      (piece : Fin P.sites.types → Fin S.pieces),
      P.dom = dom ∧ (∀ c : L.K, P.conj' (P.ι (R.conj c)) = P.ι c) ∧ (∀ c, P.conj' (P.conj' c) = c) ∧
        (∀ a, piece (Rl.siteOf a) = a) ∧ ∀ x, x.gate → x.IsRead → dom x → extra x → Rl.inputs x :=
  exists_atomPhaseData_of_density hW hsplit e he (ρT e) (hρT e heF) (T.genDataAt e) (T.genDataAt_laws e)
    (T.rays_finite_genDataAt C top finite hX hA hW hρT e) (T.omega_gen_genDataAt hW hρT e)
    (T.wval_genDataAt_mem e hTS) ha (T.diagramBlock_of_atBlock hW hsplit e he heF hρT _ hTS) A extra code

end Table

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
