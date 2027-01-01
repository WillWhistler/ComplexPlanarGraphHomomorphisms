module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelCapReadings
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelCapWitness

/-!
# The memberships of the cap rule of the prefix witness

See Lemmas 17.26, 17.24 and 12.8.

The family is the family of fibre readings at one exterior label. The frames of the atoms of the compiled expression
have reflections, and their fibre family at the tags of an atom is the family configured by the reader projectors
from a family `fam` of label blocks of the atoms. The projectors keep the labels, the reader blocks of `fam` absorb
them, and the plain roles of `fam` commute with the projectors of their sort wires. The closed values of `fam` with
its reflected copies, and of `fam` on two copies with the fibres of the letter cups (`cmpFam`), are the same at every
exterior label (`hfreeT`, `hfreeC`; Lemma 17.27). Then:

* **A group of the compiled expression is guarded** (`firstGuard_lt_of_run`): plain groups keep the even letter of the
  root, and the layers of the groups end at the empty word.
* **The summed norm of a prefix through the first guarded group is a scaled fibre reading**
  (`normSumL_mem_readings`). It is the sum over the exterior labels of the test of the decorated prefix
  (`normSumL_eq_sum_test`), a closed expression over the atoms and their reflected copies. On a prefix of whole groups
  through a guarded group the configured family evaluates as `fam` (`lvalB_prefixExpr_cfgFamily`), so the test has the
  same value at every exterior label.
* **The trace kernel of the reduced operators of a prefix through the first guarded group is a scaled fibre reading**
  (`traceKernel_mem_readings`). It is the sum over the exterior labels of the four-copy comparison
  (`sum_compareL_eq_trace`), and the four copies evaluate alike with the configured family and with `cmpFam`, the
  pure cups being the fibres of the letter cups (`lvalB_cmpE_congr`).
* **The data of the cap rule for the family of fibre readings** (`capWitnessDataReadings`): `capWitnessDataL` with
  these two memberships.
-/

@[expose] public section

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

section Members

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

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
  (par : Fin sd → ZMod 2) (parI : Fin n → ZMod 2) (hpar : ∀ g i, par (crd (g, i)) = parI i)
  (hfrL : ∀ sl v v₁ v₂ l, HomogMat parI (frL sl v v₁ v₂ l) (frSh sl (v, v₁, v₂) l))
    (hfrRL : ∀ sl (τ : Config D) h l, HomogMat parI (frRL sl τ.1 h l) (frSh sl τ l))
  (hplainL : ∀ (sl : Slot N Tb.letters Tb.signature.coupons) (τ : Config D) l, sl.Plain → HomogMat par (plainML sl l)
      (frSh sl τ l))
  (hσ : ∀ x, σc (σc x) = x) (hκ : ∀ x, L.complexEmbedding (σc x) = star (L.complexEmbedding x))
  -- the fibres, the graded frames, the pure cups and the frames of the atoms
  {ι : Type} {F : Alphabet (Option ι)} {line neutral evenSort : Option ι → Prop}
  {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp)
  (σ' : Fin Tb.letters → ι) (e : Fin D ≃ Fin Dp) {O : CodeOps F} (hO : OpsLiteral C O) (x₀ : J₀)
  (Fr : GradedFramesOn Φ (someL σ') Gl n (sOf ρ))
  (hspDual : ∀ x (m l : J₀) (h : Gl) (ι' : Fin (sOf ρ (ρ.letter x)) → Fin n), Fr.sp (ρ.letter x) m l h ι' →
    Fr.sp (ρ.letter (CompiledLetter.dualL x)) l m h⁻¹ (ι' ∘ cupRevIdx ρ (sOf ρ) (sOf_dualL ρ) x))
  (LB : LetterBends ρ F σ')
  (hform : PureCupFormL ρ Φ σ' LB (P := L.toMatrixValuePresentation D) L.complexEmbedding (sOf ρ) (sOf_dualL ρ) crd Fr)
  (Fc : ∀ G, AtomFramesL Φ C σ' (L.toMatrixValuePresentation D) L.complexEmbedding e (sOf ρ) σc
    {a | a ∈ compiledAtomsS ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G))}
    (tagCount (compiledExprOf ρ hN collect (code G)))
    (compiledMLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par)
    (grFrame Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B))
  -- the family of label blocks of the atoms and the reader projectors; the tags are grade points, so the counit is
  -- read between the projectors of its tags as its grade projectors
  (fam : ∀ G (_ : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D)
    (a : RefAtom (withReaders Tb.signature)) (b c : J₀),
    Matrix (Φ.Idx (ofList (someL σ') ((withReaders Tb.signature).output a.1)) b c)
      (Φ.Idx (ofList (someL σ') ((withReaders Tb.signature).input a.1)) b c) ℂ)
  (Pj : ∀ G (_ : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) (x : Fin Tb.letters), ℕ →
    Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ)
  (hPl : ∀ G z x t s s', Pj G z x t s s' ≠ 0 → coordLabels Φ (someL σ') x s = coordLabels Φ (someL σ') x s')
  (hRabs : ∀ G z, ReaderAbsorbs (Pj G z) (fibreBlkΨ Φ (someL σ') (fam G z)))
  (hcomm : ∀ G z k, isPlain k = true → PlainComm ρ (Pj G z) (fibreBlkΨ Φ (someL σ') (fam G z)) k)
  (hLeg : ∀ G z, ∀ a ∈ compiledAtomsS ρ (stdConfig ρ.words) (compiledGroupsOf hN ρ.words collect (code G)),
    (Fc G).Ψ a (tagPointAt ι e z ((Fc G).idx a)) = cfgFamily ρ roleOf Φ (someL σ') (Pj G z) (Pj G z) (fam G z) a)
  -- the closed values of the family with its reflected copies are the same at every exterior label
  (hfreeT : ∀ G (z : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D)
    (X : PExpr (RefAtom (withReaders Tb.signature) ⊕ RefAtom (withReaders Tb.signature))
      (inpR (fun a : RefAtom (withReaders Tb.signature) => (withReaders Tb.signature).input a.1)
        (fun a => (withReaders Tb.signature).output a.1))
      (outR (fun a : RefAtom (withReaders Tb.signature) => (withReaders Tb.signature).input a.1)
        (fun a => (withReaders Tb.signature).output a.1)) [] []) (x : J₀),
    lvalB (matRL (starRingEnd ℂ) (fibreBlkΨ Φ (someL σ') (fam G z))) X (atLabel x, ()) (atLabel x, ()) =
      lvalB (matRL (starRingEnd ℂ) (fibreBlkΨ Φ (someL σ') (fam G z))) X (atLabel x₀, ()) (atLabel x₀, ()))

/-- **The decorated prefix has the list kernel of the prefix with references**: the list kernels of the atoms with
labelled references are those of the forgotten atoms, and every reader of a prefix carries its own tag. -/
theorem lkval_prefix_forget (groups : List (Group N W)) (j : ℕ) {w : List (CompiledLetter N)}
    (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, eb⟩)
    {kt : ℕ} (t : Fin kt → Fin D) :
    PExpr.lkval (sOf ρ) (compiledKerL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t)
        (decorateL (compiledRefsL ρ (stdConfig ρ.words) groups) (compiledReaderRefsL ρ (stdConfig ρ.words) groups)
          (prefixExpr ρ eb) 0 0) =
      PExpr.lkval (sOf ρ)
        (fun a => lkerL (sOf ρ) (compiledMLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t a))
        (decorate (compiledRefs ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0) := by
  have h := lkval_decorateL_forget (sOf ρ) (compiledRefsL ρ (stdConfig ρ.words) groups)
    (compiledReaderRefsL ρ (stdConfig ρ.words) groups)
    (fun a => lkerL (sOf ρ) (compiledMLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t a))
    (prefixExpr ρ eb) 0 0 (prefix_readerRefs ρ (stdConfig ρ.words) groups j eb hb)
  rw [show (fun i => (compiledRefsL ρ (stdConfig ρ.words) groups i).1) = compiledRefs ρ (stdConfig ρ.words) groups from
    funext fun i => compiledRefsL_fst ρ (stdConfig ρ.words) groups i] at h
  exact h

include hinj hcov hσ hpar hfrL hfrRL hplainL in
/-- **The summed norm of a prefix is the sum over the exterior labels of the test of the decorated prefix**: the
prefix followed by its reflected copy. -/
theorem normSumL_eq_sum_test (groups : List (Group N W)) (j : ℕ) {w : List (CompiledLetter N)}
    (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, eb⟩)
    {kt : ℕ} (t : Fin kt → Fin D) :
    normSumL ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par (stdConfig ρ.words) groups j t =
      ∑ x : J₀, lvalB (matRL σc (compiledMLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t))
        (.comp (PExpr.embedR (decorate (compiledRefs ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0))
          (PExpr.reflectR (decorate (compiledRefs ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0)))
        (atLabel x, ()) (atLabel x, ()) := by
  set E := decorate (compiledRefs ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0 with hE
  set Mt := compiledMLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t with hMt
  rw [normSumL_eq_trace ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par hinj hcov (stdConfig ρ.words) hσ
      parI hpar hfrL hfrRL hplainL groups j eb hb [] (w.map ρ.letter) [] (by simp) t,
    stateCoefAll_congr (sOf ρ) _ E (lkval_prefix_forget ρ D roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par
      groups j eb hb t) [] (w.map ρ.letter) [],
    redOpK_stateCoefAll (sOf ρ) σc _ E [] (w.map ρ.letter) [] (by simp), Matrix.trace_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← normSq_eq_trace (sOf ρ) σc _ (by simp : w.map ρ.letter = [] ++ (w.map ρ.letter ++ [])) E x,
    lvalB_testR σc Mt E x, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hconv : ∀ y, lvalB Mt E (q, y) (atLabel x, ()) =
      PExpr.lkval (sOf ρ) (fun a => lkerL (sOf ρ) (Mt a)) E (List.ofFn q) (toListS (sOf ρ) _ y) [x] [] := fun y => by
    rw [lvalB_eq_lkval (sOf ρ) Mt (fun a => lkerL (sOf ρ) (Mt a))
      (fun a p q y x => (lkerL_ofFn (sOf ρ) (Mt a) p q y x).symm) E q y (atLabel x) (), ofFn_atLabel]
    rfl
  simp only [hconv]
  exact (sum_toListS (sOf ρ) _ (fun l => σc (PExpr.lkval (sOf ρ) (fun a => lkerL (sOf ρ) (Mt a)) E (List.ofFn q) l [x]
    []) * PExpr.lkval (sOf ρ) (fun a => lkerL (sOf ρ) (Mt a)) E (List.ofFn q) l [x] [])).symm

/-- **A group of the compiled expression is guarded**: plain groups keep the even letter of the root, and the layers of
the groups end at the empty word. -/
theorem firstGuard_lt_of_run (groups : List (Group N W))
    (hrun : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some [])
    (hkind : ∀ g ∈ groups, GroupKind g) : firstGuard groups < groups.length := by
  by_contra hlt
  have hall : ∀ g ∈ groups, ∃ pos k, g = .plain pos k ∧ isPlain k = true := by
    intro g hg
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
    obtain ⟨pos, k, hk⟩ := plain_of_lt_firstGuard groups (Nat.lt_of_lt_of_le hi (Nat.le_of_not_lt hlt))
    have hkd := hkind _ (List.getElem_mem hi)
    rw [hk] at hkd
    exact ⟨pos, k, hk, hkd⟩
  exact run_plain_ne_nil ρ groups [.even] [] 0 hall rfl
    (fun j a hj _ => by
      rcases j with _ | j
      · rfl
      · simp at hj) hrun rfl

/-- **The fibre family of the two copies of the atoms of the compiled expression and of the pure cups**: the copy `b`
of an atom has the family at the half `b` of the tags, the cup of a letter the fibre of its letter cup. -/
def cmpFam (G : NonemptyConnectedPublicGraphInput)
    (t : Fin (tagCount (compiledExprOf ρ hN collect (code G)) + tagCount (compiledExprOf ρ hN collect (code G))) →
      Fin D) :
    ∀ c : CmpAtom Tb N, ∀ b c' : J₀,
      Matrix (Φ.Idx (ofList (someL σ') (outC ρ c)) b c') (Φ.Idx (ofList (someL σ') (inpC c)) b c') ℂ
  | (b, .inl a) => fam G (halfTuple b t) a
  | (_, .inr y) => fun b c' => Φ.map ⟨LB.cupF y, (LB.cupF_real y).mem⟩ b c'

-- the closed values of the family on two copies with the letter cups, with its reflected copies, are the same at
-- every exterior label
variable (hfreeC : ∀ G (t : Fin (tagCount (compiledExprOf ρ hN collect (code G)) +
    tagCount (compiledExprOf ρ hN collect (code G))) → Fin D)
    (X : PExpr (CmpAtom Tb N ⊕ CmpAtom Tb N) (inpR inpC (outC ρ)) (outR inpC (outC ρ)) [] []) (x : J₀),
  lvalB (matRL (starRingEnd ℂ) (fibreBlkΨ Φ (someL σ') (inp := inpC) (out := outC ρ)
      (cmpFam ρ hN collect code D Φ σ' LB fam G t))) X (atLabel x, ()) (atLabel x, ()) =
    lvalB (matRL (starRingEnd ℂ) (fibreBlkΨ Φ (someL σ') (inp := inpC) (out := outC ρ)
      (cmpFam ρ hN collect code D Φ σ' LB fam G t))) X (atLabel x₀, ()) (atLabel x₀, ()))

end Members

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
