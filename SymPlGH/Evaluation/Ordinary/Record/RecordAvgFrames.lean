module

public import SymPlGH.Evaluation.Ordinary.Record.PhysFrameProj
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelLoopReadings
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelFlipValues
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledCopies
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelLastUnion

@[expose] public section

attribute [local simp] Function.swap

/-!
# The entries at the labels, the averaged record and its memberships

Only the final averaging operation sums that label (Theorem 17.23, Lemmas 17.19 and 17.27).

For an input `G` and a tuple of tags `z` let `entryAt G z x` be the value of the labelled template of the compiled
expression with the labelled table at the exterior label `x`. Then:

* **the entry at a label is the labelled fibre evaluation at that label** (`entryAt_eq_lvalB_fam`, with a
  free label): through the labelled frames of the atoms it is the labelled evaluation of the configured family
  (`entryAt_eq_lvalB_relL`), and the absorption of the reader projectors gives the family of label blocks of the atoms
  (`absorb_cfgFamily_atoms`);
* **the record of tables satisfying the averaged identity is the average of the entries over the labels**
  (`tupleRecord_eq_avg`), and it is a scaled fibre reading at one label (`tupleRecord_mem_loop`), since the sum of the
  entries over the labels is (`sumEntry_mem_loop`);
* **the last comparison kernel** `H(z, w) = Σ_x σ(entryAt G z x) entryAt G w x` is a scaled fibre reading on the joined
  tuples (`lastKernel_mem_loop`): the two copies of the compiled expression, the first reflected, composed at the empty
  word, have at the exterior label `x` the product of the two entries, and one loop averages the whole comparison.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record SymPlGH.GHStatement
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Odd.Record SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary Strand LabelProp CodeLegs SymPlGH.Geometry
open Matrix
open scoped Matrix BigOperators

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- A closed labelled evaluation summed over the inner labels of the empty word is its term at the outer label. -/
theorem sum_path_nil_of_ends {n : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {K : Type} [AddCommMonoid K]
    (f : Path Λ ([] : List (Fin n)) × Unit → K) (x : Λ) (h : ∀ m, f m ≠ 0 → m.1 0 = x) :
    ∑ m, f m = f (atLabel x, ()) := by
  rw [Fintype.sum_eq_single (atLabel x, ())]
  intro m hm
  by_contra hne
  apply hm
  have h0 := h m hne
  refine Prod.ext (funext fun i => ?_) rfl
  have : i = 0 := Fin.ext (by
    have h' := i.isLt
    simp only [List.length_nil, zero_add, Nat.lt_one_iff] at h'
    simp)
  subst this
  exact h0

/-- **The product of a reflected closed evaluation and a closed evaluation at one exterior label** is the product of
their two values there. -/
theorem reflect_mul_closed_apply {n : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {A : Type} {inp out : A → List (Fin n)}
    {dim : Fin n → ℕ} {K : Type} [CommRing K] (σ : K →+* K)
    (blk : ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K)
    (F₁ F₂ : PExpr A inp out [] []) (x : Λ) :
    ((lvalB blk F₁)ᵀ.map σ * lvalB blk F₂) (atLabel x, ()) (atLabel x, ()) =
      σ (lvalB blk F₁ (atLabel x, ()) (atLabel x, ())) * lvalB blk F₂ (atLabel x, ()) (atLabel x, ()) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.map_apply, Matrix.transpose_apply]
  exact sum_path_nil_of_ends _ x fun m hm =>
    (lvalB_ends_of_ne blk F₂ m (atLabel x, ()) (right_ne_zero_of_mul hm)).1

section Entries

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L} [NeZero Tb.letters]
  {N : ℕ} [NeZero N] {W : Type}
  (ρ : CompiledRoles Tb N W) (hN : 0 < N)
  (collect : List (LineLetter N) → Option (List W))
  (hcollect : ∀ occ bs, collect occ = some bs → (bs.flatMap ρ.words).Perm occ)
  (code : NonemptyConnectedPublicGraphInput → PlaneTreeCode)
  (hcode : ∀ G : NonemptyConnectedPublicGraphInput,
    PlaneTreeCorrectOn (farOne G.val.val.val.edges) ((List.range G.val.val.val.vertices).map fun i => (false, i))
      G.val.val.val.edges.length (legsOne G.val.val.val.edges) (code G))
  (D : ℕ) [NeZero D]
  (roleOf : Fin Tb.signature.coupons → CompiledRole N W) (hcov : ∀ c, ρ.coupon (roleOf c) = c)
  (hinj : ∀ k, roleOf (ρ.coupon k) = k)
  {Gl : Type} [CommGroup Gl] [DecidableEq Gl] (tagTr : Fin D → Gl)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction Gl J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  (trXL : Bool → J₀ → J₀ → Gl)
  {nJ : ℕ} (eJ : J₀ ≃ Fin nJ)
  {n sd : ℕ} [NeZero sd] (crd : Gl × Fin n ↪ Fin sd)
  (frL : Slot N Tb.letters Tb.signature.coupons → Fin D → Fin D → Fin D → J₀ →
      Matrix (Fin n) (Fin n) L.K)
  (frRL : Slot N Tb.letters Tb.signature.coupons → Fin D → Gl → J₀ → Matrix (Fin n) (Fin n) L.K)
  (frSh : Slot N Tb.letters Tb.signature.coupons → Config D → J₀ → ZMod 2)
  (plainML : Slot N Tb.letters Tb.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) L.K) (σc : L.K →+* L.K)
  (par : Fin sd → ZMod 2)

variable {ι : Type} {F : Alphabet (Option ι)} {line neutral evenSort : Option ι → Prop}
  {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp)
  (σ' : Fin Tb.letters → ι) (e : Fin D ≃ Fin Dp)
  (Wf : NonemptyConnectedPublicGraphInput → ∀ x (_ _ : J₀),
    Matrix (Fin (strandDim (d := sd) (sOf ρ) x)) (Fin (pdim Φ (someL σ') x)) ℂ)
  (Rl : ∀ G, AtomRelL Φ C σ' (L.toMatrixValuePresentation D) L.complexEmbedding e (sOf ρ)
    {a | a ∈ compiledAtomsS ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G))}
    (tagCount (compiledExprOf ρ hN collect (code G)))
    (compiledMLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par) (Wf G))

include hcollect hcode hinj hcov in
/-- **The entry at a label is the labelled evaluation of the configured family at that label** (Lemma 17.27,
with a free label): through the labelled frames of the atoms. -/
theorem entryAt_eq_lvalB_relL (G : NonemptyConnectedPublicGraphInput)
    (z : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) (x : J₀) :
    L.complexEmbedding (entryAt ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G z x) =
      lvalB (fibreBlkΨ Φ (someL σ') fun a => (Rl G).Ψ a (tagPointAt ι e z ((Rl G).idx a)))
        (compiledRefExpr ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G)))
        (atLabel x, ()) (atLabel x, ()) := by
  set groups := compiledGroupsOf hN ρ.words collect (code G) with hgroups
  have hfit : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some [] :=
    compiledGroupsOf_run_of_correct ρ.words hN collect hcollect (hcode G) legsOne_fst_all
  have hS : ∀ a ∈ PExpr.atoms (compiledRefExprL ρ (stdConfig ρ.words) groups),
      a ∈ forgetL ⁻¹' {a | a ∈ compiledAtomsS ρ (stdConfig ρ.words) groups} := by
    intro a ha
    show forgetL a ∈ compiledAtomsS ρ (stdConfig ρ.words) groups
    rw [← compiledAtomsSL_forget ρ (stdConfig ρ.words)]
    exact List.mem_map_of_mem (by rw [← atoms_compiledRefExprL ρ (stdConfig ρ.words) _ hfit]; exact ha)
  rw [entryAt, compiledTemplateSL_eq_lvalB ρ roleOf tagTr lineR trXL eJ x crd frL frRL frSh plainML σc par hinj
    (stdConfig ρ.words) hcov z groups hfit]
  refine (map_lvalB_closed_relL ((Rl G).comap forgetL) (compiledRefExprL ρ (stdConfig ρ.words) groups) hS z x).trans ?_
  exact congrFun (congrFun (lvalB_compiledRefExprL_forget ρ (stdConfig ρ.words) groups hfit
    (fibreBlkΨ Φ (someL σ') fun a => (Rl G).Ψ a (tagPointAt ι e z ((Rl G).idx a)))) _) _

variable (fam : ∀ G (_ : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D)
    (a : RefAtom (withReaders Tb.signature)) (b c : J₀),
    Matrix (Φ.Idx (ofList (someL σ') ((withReaders Tb.signature).output a.1)) b c)
      (Φ.Idx (ofList (someL σ') ((withReaders Tb.signature).input a.1)) b c) ℂ)
  (Pj Pg : ∀ G (_ : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) (x : Fin Tb.letters), ℕ →
    Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ)
  (hPl : ∀ G z x t s s', Pj G z x t s s' ≠ 0 → coordLabels Φ (someL σ') x s = coordLabels Φ (someL σ') x s')
  (hPg : ∀ G z x t s s', Pg G z x t s s' ≠ 0 → coordLabels Φ (someL σ') x s = coordLabels Φ (someL σ') x s')
  (hRabs : ∀ G z, ReaderAbsorbs (Pj G z) (fibreBlkΨ Φ (someL σ') (fam G z)))
  (hRabsG : ∀ G z, ReaderAbsorbs (Pg G z) (fibreBlkΨ Φ (someL σ') (fam G z)))
  (hcomm : ∀ G z k, isPlain k = true → PlainComm ρ (Pg G z) (fibreBlkΨ Φ (someL σ') (fam G z)) k)
  (hLeg : ∀ G z, ∀ a ∈ compiledAtomsS ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G)),
    (Rl G).Ψ a (tagPointAt ι e z ((Rl G).idx a)) = cfgFamily ρ roleOf Φ (someL σ') (Pj G z) (Pg G z) (fam G z) a)

include hcollect hcode hinj hcov hPl hPg hRabs hRabsG hcomm hLeg in
/-- **The entry at a label is the labelled evaluation of the family of label blocks at that label** (with a
free label): the reader projectors are absorbed at every exterior label. -/
theorem entryAt_eq_lvalB_fam (G : NonemptyConnectedPublicGraphInput)
    (z : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) (x : J₀) :
    L.complexEmbedding (entryAt ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G z x) =
      lvalB (fibreBlkΨ Φ (someL σ') (fam G z))
        (compiledRefExpr ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G)))
        (atLabel x, ()) (atLabel x, ()) := by
  have hfit := compiledGroupsOf_run_of_correct ρ.words hN collect hcollect (hcode G) legsOne_fst_all
  rw [entryAt_eq_lvalB_relL ρ hN collect hcollect code hcode D roleOf hcov hinj tagTr lineR trXL eJ crd frL frRL frSh
    plainML σc par Φ C σ' e Wf Rl G z x]
  exact absorb_cfgFamily_atoms ρ roleOf Φ (someL σ') (Pj G z) (Pg G z) (hPl G z) (hPg G z) (fam G z)
    (fun a => (Rl G).Ψ a (tagPointAt ι e z ((Rl G).idx a))) hinj (hRabs G z) (hRabsG G z) (hcomm G z)
    (compiledGroupsOf hN ρ.words collect (code G)) (groupKind_compiledGroupsOf hN ρ.words collect (code G)) hfit
    (hLeg G z) x

variable {O : CodeOps F} (hO : OpsLiteral C O) (x₀ : J₀) (hL : LoopAverage C x₀)

include hcollect hcode hinj hcov hL Rl in
/-- **The sum of the entries over the labels is a scaled fibre reading at one label** (Lemma 17.24). -/
theorem sumEntry_mem_loop (G : NonemptyConnectedPublicGraphInput) :
    (fun z : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D =>
      ∑ x : J₀, entryAt ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G z x) ∈
      (readingFamily C (L.toMatrixValuePresentation D) L.complexEmbedding e x₀ O hO).scaled.functions
        (tagCount (compiledExprOf ρ hN collect (code G))) := by
  set groups := compiledGroupsOf hN ρ.words collect (code G) with hgroups
  have hfit : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some [] :=
    compiledGroupsOf_run_of_correct ρ.words hN collect hcollect (hcode G) legsOne_fst_all
  have hS : ∀ a ∈ PExpr.atoms (compiledRefExprL ρ (stdConfig ρ.words) groups),
      a ∈ forgetL ⁻¹' {a | a ∈ compiledAtomsS ρ (stdConfig ρ.words) groups} := by
    intro a ha
    show forgetL a ∈ compiledAtomsS ρ (stdConfig ρ.words) groups
    rw [← compiledAtomsSL_forget ρ (stdConfig ρ.words)]
    exact List.mem_map_of_mem (by rw [← atoms_compiledRefExprL ρ (stdConfig ρ.words) _ hfit]; exact ha)
  rw [show (fun z : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D =>
      ∑ x : J₀, entryAt ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G z x) =
    fun z => ∑ x : J₀, lvalB (fun a => compiledMLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par z
      (forgetL a)) (compiledRefExprL ρ (stdConfig ρ.words) groups) (atLabel x, ()) (atLabel x, ()) from
    funext fun z => Finset.sum_congr rfl fun x _ => compiledTemplateSL_eq_lvalB ρ roleOf tagTr lineR trXL eJ x crd frL
      frRL frSh plainML σc par hinj (stdConfig ρ.words) hcov z groups hfit]
  exact sum_mem_scaled_of_loop hO ((Rl G).comap forgetL) (compiledRefExprL ρ (stdConfig ρ.words) groups) hS x₀ hL

variable (Fc : ∀ G, AtomFramesL Φ C σ' (L.toMatrixValuePresentation D) L.complexEmbedding e (sOf ρ) σc
    {a | a ∈ compiledAtomsS ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G))}
    (tagCount (compiledExprOf ρ hN collect (code G)))
    (compiledMLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par) (Wf G))

include hcollect hcode hinj hcov hL Fc in
/-- **The last comparison kernel is a scaled fibre reading on the joined tuples** (Lemma 17.26):
the two copies of the compiled expression, the first reflected, composed at the empty word, read at the exterior
label `x` the product `σ(entryAt G z x) entryAt G w x`, and one loop averages the whole comparison. -/
theorem lastKernel_mem_loop (G : NonemptyConnectedPublicGraphInput) :
    (fun u => lastKernel ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G u) ∈
      (readingFamily C (L.toMatrixValuePresentation D) L.complexEmbedding e x₀ O hO).scaled.functions
        (tagCount (compiledExprOf ρ hN collect (code G)) + tagCount (compiledExprOf ρ hN collect (code G))) := by
  set groups := compiledGroupsOf hN ρ.words collect (code G) with hgroups
  have hfit : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some [] :=
    compiledGroupsOf_run_of_correct ρ.words hN collect hcollect (hcode G) legsOne_fst_all
  set E := compiledRefExprL ρ (stdConfig ρ.words) groups with hE
  have hS : ∀ a ∈ PExpr.atoms E, a ∈ forgetL ⁻¹' {a | a ∈ compiledAtomsS ρ (stdConfig ρ.words) groups} := by
    intro a ha
    show forgetL a ∈ compiledAtomsS ρ (stdConfig ρ.words) groups
    rw [← compiledAtomsSL_forget ρ (stdConfig ρ.words)]
    exact List.mem_map_of_mem (by rw [← atoms_compiledRefExprL ρ (stdConfig ρ.words) _ hfit]; exact ha)
  set X := PExpr.comp (PExpr.embedR (PExpr.copyAt true E)) (PExpr.reflectR (PExpr.copyAt false E)) with hX
  let B : (Fin (tagCount (compiledExprOf ρ hN collect (code G)) + tagCount (compiledExprOf ρ hN collect (code G))) →
      Fin D) → ∀ y : Bool × RefAtomL (withReaders Tb.signature) (1 + 2 * N),
      Path J₀ ((withReaders Tb.signature).input y.2.1) → Path J₀ ((withReaders Tb.signature).output y.2.1) →
      Matrix (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders Tb.signature).output y.2.1))
        (WordIdx (strandDim (d := sd) (sOf ρ)) ((withReaders Tb.signature).input y.2.1)) L.K :=
    fun u y => compiledMLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (halfTuple y.1 u) (forgetL y.2)
  have hval : ∀ u x, lvalB (matRL σc (B u)) X (atLabel x, ()) (atLabel x, ()) =
      σc (entryAt ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G
        (halfTuple false u) x) *
      entryAt ρ hN collect code D roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par G
        (halfTuple true u) x := by
    intro u x
    have hXv : lvalB (matRL σc (B u)) X = lvalB (matRL σc (B u)) (PExpr.reflectR (PExpr.copyAt false E)) *
        lvalB (matRL σc (B u)) (PExpr.embedR (PExpr.copyAt true E)) := rfl
    rw [hXv, lvalB_reflectR, lvalB_embedR, reflect_mul_closed_apply, lvalB_copyAt false (B u) E,
      lvalB_copyAt true (B u) E]
    rw [entryAt, entryAt, compiledTemplateSL_eq_lvalB ρ roleOf tagTr lineR trXL eJ x crd frL frRL frSh plainML σc par
      hinj (stdConfig ρ.words) hcov (halfTuple false u) groups hfit, compiledTemplateSL_eq_lvalB ρ roleOf tagTr lineR
      trXL eJ x crd frL frRL frSh plainML σc par hinj (stdConfig ρ.words) hcov (halfTuple true u) groups hfit]
    rfl
  have hXS : ∀ y ∈ PExpr.atoms X, y ∈ reflSet {x : Bool × RefAtomL (withReaders Tb.signature) (1 + 2 * N) |
      x.2 ∈ forgetL ⁻¹' {a | a ∈ compiledAtomsS ρ (stdConfig ρ.words) groups}} := by
    intro y hy
    simp only [hX, PExpr.atoms, List.mem_append, atoms_embedR, List.mem_map] at hy
    rcases hy with ⟨a, ha, rfl⟩ | hy
    · rw [atoms_copyAt, List.mem_map] at ha
      obtain ⟨a', ha', rfl⟩ := ha
      exact hS a' ha'
    · obtain ⟨a, ha, rfl⟩ := atoms_reflectR _ y hy
      rw [atoms_copyAt, List.mem_map] at ha
      obtain ⟨a', ha', rfl⟩ := ha
      exact hS a' ha'
  obtain ⟨c, hc, f, hf, hfe⟩ := sum_mem_scaled_of_loop hO (((Fc G).comap forgetL).copies.reflect hO) X hXS x₀ hL
  refine ⟨c, hc, f, hf, funext fun u => ?_⟩
  exact (Finset.sum_congr rfl fun x _ => hval u x).symm.trans (congrFun hfe u)

end Entries

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
