module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCupAssembly
public import SymPlGH.Evaluation.Ordinary.Record.Q.QTemplateReads

@[expose] public section

attribute [local simp] Function.swap

/-!
# The comparison templates of a type Q record read the four-copy expressions

See Lemmas 17.26 and 17.27.

Atoms with equal words and equal blocks have equal labelled evaluations (`lvalB_atom_heq`), and so have their padded
blocks (`padBlk_heq`); exchanged atoms with conjugate transposed blocks have conjugate transposed evaluations
(`lvalB_swap_of_heq`, `padBlk_swap_heq`). Layers that run keep as many label references as letters
(`length_layersStateSL_labs`). In the rotation by the letter `i` of bent letters, the outer label of its cup is the
label back over the bent letters after it and the middle label one step further back (`rot_labels`,
`wiresPath_cup`).

A coded copy of the decorated prefix state is determined along the walk of its label references at the tuple it reads
(`detV_qCopy`), from the propagated form of the prefix state. The cups and caps of a rotation whose local matrices are
their blocks at the label paths of their label references have their blocks at the labels of the walk
(`qRotLocal_of`). The exterior of the second copy is the label back over the bent second `L` from the label after the
first `L`, that of the third copy back over the bent second `L U` from the label after the first `L` and the second
`U`; on tuples agreeing at the key of the step the two walks agree on `U` (`inputLabs_eq_of_key`). So the labelled
four-copy expression has at every exterior label its value at local matrices with these local data
(`QCmpLocal`, `lvalB_qCmpExpr_local`), and the comparison template reads it with the padded blocks (`qReads_cmp`),
the hypothesis of `qCapLinks_reads`, whose other block hypotheses follow from the local data (`qPad_hcoupF`,
`qPad_hcoupT`, `qPad_hsw`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix
open scoped Matrix BigOperators Kronecker

/-! ## Atoms along equalities of their words -/

section Atoms

variable {n : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {dim : Fin n → ℕ} {K : Type} [CommRing K]

/-- The labelled evaluation of an atom with words `u`, `v` and blocks `X`. -/
def atomLval (u v : List (Fin n)) (X : Path Λ u → Path Λ v → Matrix (WordIdx dim v) (WordIdx dim u) K) :
    Matrix (Path Λ v × WordIdx dim v) (Path Λ u × WordIdx dim u) K :=
  fun y x => if y.1 0 = x.1 0 ∧ y.1 (Fin.last _) = x.1 (Fin.last _) then X x.1 y.1 y.2 x.2 else 0

/-- The labelled atom value respects heterogeneous equality. -/
theorem atomLval_heq {u u' v v' : List (Fin n)} (hu : u = u') (hv : v = v')
    {X : Path Λ u → Path Λ v → Matrix (WordIdx dim v) (WordIdx dim u) K}
    {X' : Path Λ u' → Path Λ v' → Matrix (WordIdx dim v') (WordIdx dim u') K} (h : HEq X X') :
    HEq (atomLval u v X) (atomLval u' v' X') := by
  subst hu; subst hv; rw [eq_of_heq h]

/-- Atoms with equal words and equal blocks have equal labelled evaluations. -/
theorem lvalB_atom_heq {A A' : Type} {inp out : A → List (Fin n)} {inp' out' : A' → List (Fin n)}
    (blk : ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K)
    (blk' : ∀ a, Path Λ (inp' a) → Path Λ (out' a) → Matrix (WordIdx dim (out' a)) (WordIdx dim (inp' a)) K)
    (a : A) (a' : A') (hi : inp a = inp' a') (ho : out a = out' a') (h : HEq (blk a) (blk' a')) :
    HEq (lvalB blk (PExpr.atom (inp := inp) (out := out) a)) (lvalB blk' (PExpr.atom (inp := inp') (out := out') a')) :=
  atomLval_heq (dim := dim) hi ho h

/-- The value of a cast expression is heterogeneously equal to that of the expression. -/
theorem value_castP_heq {A : Type} {inp out : A → List (Fin n)}
    (M : ∀ a, Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K) {u u' v v' : List (Fin n)} (hu : u = u')
    (hv : v = v') (e : PExpr A inp out u v) : HEq (PExpr.value dim M (castP hu hv e)) (PExpr.value dim M e) := by
  subst hu; subst hv; rfl

/-- The labelled atom value commutes with conjugation. -/
theorem atomLval_conj (σ : K →+* K) (u v : List (Fin n))
    (X : Path Λ u → Path Λ v → Matrix (WordIdx dim v) (WordIdx dim u) K) :
    atomLval v u (fun q p => (X p q)ᵀ.map σ) = (atomLval u v X)ᵀ.map σ := by
  ext y x
  simp only [atomLval, Matrix.map_apply, Matrix.transpose_apply]
  by_cases h : x.1 0 = y.1 0 ∧ x.1 (Fin.last _) = y.1 (Fin.last _)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h.1.symm, h.2.symm⟩), ite_eq_left_of_eq_true _ _ (eq_true h)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' => h ⟨h'.1.symm, h'.2.symm⟩),
      ite_eq_right_of_eq_false _ _ (eq_false h),
      map_zero]

/-- An atom whose exchange has the conjugate transposed blocks has the conjugate transposed labelled evaluation. -/
theorem lvalB_swap_of_heq {A : Type} {inp out : A → List (Fin n)} (σ : K →+* K)
    (blk : ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K)
    (sw : A → A) (hi : ∀ a, inp (sw a) = out a) (ho : ∀ a, out (sw a) = inp a)
    (h : ∀ a, HEq (blk (sw a)) (fun (q : Path Λ (out a)) (p : Path Λ (inp a)) => (blk a p q)ᵀ.map σ)) (a : A) :
    lvalB blk (castP (hi a) (ho a) (.atom (sw a))) = (lvalB blk (.atom a))ᵀ.map σ := by
  refine eq_of_heq ((lvalB_castP_heq blk _ _ _).trans ?_)
  show HEq (atomLval (inp (sw a)) (out (sw a)) (blk (sw a))) ((atomLval (inp a) (out a) (blk a))ᵀ.map σ)
  rw [← atomLval_conj]
  exact atomLval_heq (hi a) (ho a) (h a)

/-- An atom whose exchange has the conjugate transposed local matrix has the conjugate transposed value. -/
theorem value_swap_of_heq {A : Type} {inp out : A → List (Fin n)} (σ : K →+* K)
    (M : ∀ a, Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K)
    (sw : A → A) (hi : ∀ a, inp (sw a) = out a) (ho : ∀ a, out (sw a) = inp a)
    (h : ∀ a, HEq (M (sw a)) ((M a)ᵀ.map σ)) (a : A) :
    PExpr.value dim M (castP (hi a) (ho a) (.atom (sw a))) = (M a)ᵀ.map σ :=
  eq_of_heq ((value_castP_heq M _ _ _).trans (h a))

variable {dB : Fin n → ℕ} (emb : ∀ x, Fin (dim x) → Fin (dB x))

/-- The blocks `X` of an atom with words `u`, `v`, extended by zero off the embedded coordinates. -/
def padX (u v : List (Fin n)) (X : Path Λ u → Path Λ v → Matrix (WordIdx dim v) (WordIdx dim u) K) :
    Path Λ u → Path Λ v → Matrix (WordIdx dB v) (WordIdx dB u) K :=
  fun p q j i => ∑ j₀, ∑ i₀, (if j = padWordEmb emb v j₀ then 1 else 0) *
    (if i = padWordEmb emb u i₀ then 1 else 0) * X p q j₀ i₀

/-- Padding respects heterogeneous equality along equal words. -/
theorem padX_heq {u u' v v' : List (Fin n)} (hu : u = u') (hv : v = v')
    {X : Path Λ u → Path Λ v → Matrix (WordIdx dim v) (WordIdx dim u) K}
    {X' : Path Λ u' → Path Λ v' → Matrix (WordIdx dim v') (WordIdx dim u') K} (h : HEq X X') :
    HEq (padX emb u v X) (padX emb u' v' X') := by
  subst hu; subst hv; rw [eq_of_heq h]

/-- Padded blocks of atoms with equal words and equal blocks are equal. -/
theorem padBlk_heq {A A' : Type} {inp out : A → List (Fin n)} {inp' out' : A' → List (Fin n)}
    (blk : ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K)
    (blk' : ∀ a, Path Λ (inp' a) → Path Λ (out' a) → Matrix (WordIdx dim (out' a)) (WordIdx dim (inp' a)) K)
    (a : A) (a' : A') (hi : inp a = inp' a') (ho : out a = out' a') (h : HEq (blk a) (blk' a')) :
    HEq (padBlk emb blk a) (padBlk emb blk' a') :=
  padX_heq emb hi ho h


/-- Padding commutes with conjugation. -/
theorem padX_conj (σ : K →+* K) (u v : List (Fin n))
    (X : Path Λ u → Path Λ v → Matrix (WordIdx dim v) (WordIdx dim u) K) :
    padX emb v u (fun q p => (X p q)ᵀ.map σ) = fun q p => (padX emb u v X p q)ᵀ.map σ := by
  funext q p
  ext j i
  simp only [padX, Matrix.map_apply, Matrix.transpose_apply, map_sum, map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₀ _ => Finset.sum_congr rfl fun j₀ _ => ?_
  split_ifs <;> simp_all

/-- **Padded blocks of exchanged atoms**: when the exchange of an atom has the conjugate transposed blocks, so has the
exchange of its padded blocks. -/
theorem padBlk_swap_heq {A : Type} {inp out : A → List (Fin n)} (σ : K →+* K)
    (blk : ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K)
    (sw : A → A) (hi : ∀ a, inp (sw a) = out a) (ho : ∀ a, out (sw a) = inp a)
    (h : ∀ a, HEq (blk (sw a)) (fun (q : Path Λ (out a)) (p : Path Λ (inp a)) => (blk a p q)ᵀ.map σ)) (a : A) :
    HEq (padBlk emb blk (sw a)) (fun (q : Path Λ (out a)) (p : Path Λ (inp a)) => (padBlk emb blk a p q)ᵀ.map σ) := by
  have h1 : HEq (padX emb (inp (sw a)) (out (sw a)) (blk (sw a)))
      (padX emb (out a) (inp a) (fun (q : Path Λ (out a)) (p : Path Λ (inp a)) => (blk a p q)ᵀ.map σ)) :=
    padX_heq emb (hi a) (ho a) (h a)
  rw [padX_conj] at h1
  exact h1

end Atoms

/-! ## Labels of rotations -/

section RotLabels

variable {Gl : Type} [_root_.Group Gl] {J₀ : Type} [MulAction Gl J₀] {D nC : ℕ} [NeZero D] [NeZero nC]
  (tagS : Fin D → Gl)
  (codeS : Fin nC → Gl)

/-- Reversing a label value twice gives it back. -/
theorem revVal_revVal (v : LabVal D nC) : revVal (revVal v) = v := by
  obtain ⟨a, b, c, o⟩ := v
  simp [revVal]

/-- Following a wire and its reverse returns to the label. -/
theorem wiresLabel_rev_step (m : J₀) (v : LabVal D nC) :
    wiresLabel tagS codeS (wiresLabel tagS codeS m [revVal v]) [v] = m := by
  have h := wiresLabel_reverse tagS codeS m [revVal v]
  simpa only [List.reverse_singleton, List.map_cons, List.map_nil, revVal_revVal] using h

/-- **The labels of the rotation by the letter `i`**: from the label `C` back over the bent letters `S` to the start
`e`, the label after `i + 1` letters is the label `st` back over the bent letters after `i`, and the label after `i`
letters is the label one step back from `st` over the letter `i`. -/
theorem rot_labels (C : J₀) (S : List (LabRef nC)) (z : List (Fin D) × List (Fin D)) (i : ℕ) (hi : i < S.length) :
    wiresLabel tagS codeS (wiresLabel tagS codeS C ((bentLabs S).map (refLab z))) ((S.take (i + 1)).map (refLab z)) =
      wiresLabel tagS codeS C ((bentLabs (S.drop (i + 1))).map (refLab z)) ∧
    wiresLabel tagS codeS (wiresLabel tagS codeS C ((bentLabs S).map (refLab z))) ((S.take i).map (refLab z)) =
      wiresLabel tagS codeS (wiresLabel tagS codeS C ((bentLabs (S.drop (i + 1))).map (refLab z)))
        [revVal (refLab z S[i])] := by
  have hS : bentLabs S = bentLabs (S.drop (i + 1)) ++ bentLabs (S.take (i + 1)) := by
    rw [← bentLabs_append, List.take_append_drop]
  have h1 : wiresLabel tagS codeS (wiresLabel tagS codeS C ((bentLabs S).map (refLab z)))
      ((S.take (i + 1)).map (refLab z)) = wiresLabel tagS codeS C ((bentLabs (S.drop (i + 1))).map (refLab z)) := by
    rw [hS, List.map_append, wiresLabel_append, wiresLabel_bentLabs]
  refine ⟨h1, ?_⟩
  rw [← h1, List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, wiresLabel_append]
  exact (wiresLabel_reverse tagS codeS _ [refLab z S[i]]).symm

/-- The label path of a cup at the start `st` with the legs of a letter crossed back and forth is the cup path of
`st` and the label one step back. -/
theorem wiresPath_cup {n' : ℕ} (a b : Fin n') (st : J₀) (v : LabVal D nC) :
    (wiresPath tagS codeS st [revVal v, v] : Path J₀ [a, b]) =
      cupPath a b st (wiresLabel tagS codeS st [revVal v]) := by
  funext k; obtain ⟨k, hk⟩ := k
  rcases k with _ | _ | _ | k
  · rfl
  · rfl
  · show wiresLabel tagS codeS st [revVal v, v] = st
    rw [show [revVal v, v] = [revVal v] ++ [v] from rfl, wiresLabel_append, wiresLabel_rev_step]
  · simp at hk; omega

end RotLabels

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary CodeLegs SymPlGH.Complexity SymPlGH.Complexity.Structured

/-! ## The label references of a prefix that runs -/

section Labels

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (cfg : ConfigRule N W)

/-- **Layers that run keep as many label references as letters.** -/
theorem length_layersStateSL_labs : ∀ (Ls : List (Layer N W)) (w : List (CompiledLetter N)) (rs : List TagRef)
    (ls : List (LabRef (1 + 2 * N))) (t : ℕ) (w' : List (CompiledLetter N)),
    runLayers ρ.words w Ls = some w' → ls.length = w.length →
      (layersStateSL ρ cfg Ls w rs ls t).2.2.1.length = w'.length
  | [], w, _, _, _, w', h, hl => by
    simp only [runLayers, Option.some.injEq] at h
    subst h; exact hl
  | ⟨pos, .read a⟩ :: rest, w, rs, ls, t, w', h, hl => by
    simp only [runLayers] at h
    split_ifs at h with hf
    have hsame : Layer.apply ρ.words ⟨pos, .read a⟩ w = w := by
      have hsplit := Layer.split_of_fits ⟨pos, .read a⟩ w hf
      simpa [Layer.apply, LayerOp.output, LayerOp.input] using hsplit
    rw [hsame] at h
    exact length_layersStateSL_labs rest w _ _ _ w' h (by simp [hl])
  | ⟨pos, .role k⟩ :: rest, w, rs, ls, t, w', h, hl => by
    simp only [runLayers] at h
    split_ifs at h with hf
    refine length_layersStateSL_labs rest _ _ _ _ w' h ?_
    have h1 := hf.1
    simp only [LayerOp.input] at h1
    simp only [Layer.apply, LayerOp.output, LayerOp.input, List.length_append, List.length_take, List.length_drop,
      outLabs_length, hl]

end Labels

/-- The labels of the letter legs are the given labels. -/
theorem map_snd_qLegXs {N : ℕ} (w : List (CompiledLetter N)) (ls : List (LabRef (1 + 2 * N)))
    (h : ls.length = w.length) : (qLegXs w ls).map Prod.snd = ls := by
  apply List.ext_getElem (by simp [qLegXs, h])
  intro k h1 h2
  simp [qLegXs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- Resolving selected references is resolving at the selected pair. -/
theorem map_refLab_which {nC D : ℕ} [NeZero D] (z : List (Fin D) × List (Fin D)) (b : Bool) (S : List (LabRef nC)) :
    (S.map (whichLabRef b)).map (refLab z) = S.map (refLab (whichPair b z)) := by
  simp only [List.map_map, Function.comp_def, refLab_whichLabRef]

/-- Resolving the bent selected references is resolving the bent references at the selected pair. -/
theorem map_refLab_bent_which {nC D : ℕ} [NeZero D] [NeZero nC] (z : List (Fin D) × List (Fin D)) (b : Bool)
    (S : List (LabRef nC)) :
    (bentLabs (S.map (whichLabRef b))).map (refLab z) = (bentLabs S).map (refLab (whichPair b z)) := by
  rw [bentLabs_which, map_refLab_which]

/-! ## The copies and the rotations at the local matrices of the label references -/

section Copies

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W)
  (roleOf : Fin Tb.signature.coupons → CompiledRole N W) (hinj : ∀ k, roleOf (ρ.coupon k) = k) [NeZero Tb.letters]
  {D : ℕ} [NeZero D] (tagTr : Fin D → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  {dQ : Fin Tb.letters → ℕ} {K : Type} [CommRing K] {kt : ℕ}
  (Bf : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx dQ ((withReaders Tb.signature).output a.1)) (WordIdx dQ ((withReaders Tb.signature).input a.1)) K)
  (hsupp : ∀ t a p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p ≠ some q →
    Bf t a p q = 0)
  (cfg : ConfigRule N W)
  (blkQu : ∀ o : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N), Path J₀ (qInpQ ρ o) →
    Path J₀ (qOutQ ρ o) → Matrix (WordIdx dQ (qOutQ ρ o)) (WordIdx dQ (qInpQ ρ o)) K)

include hinj in
/-- **A coded copy of the decorated prefix state is determined at every exterior label** along the walk of its
label references at a tuple, with its value at local matrices which on its codes are the local matrices of the label
references from that exterior, when its codes have the blocks of the forgotten atoms at the tuple. -/
theorem detV_qCopy (t : Fin kt → Fin D)
    (g : Fin (withReaders Tb.signature).coupons × TagRefsL (1 + 2 * N) →
      Fin (withReaders Tb.signature).coupons × TagRefsL (1 + 2 * N)) (hg : ∀ c, (g c).1 = c.1)
    (M : ∀ o : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N),
      Matrix (WordIdx dQ (qOutQ ρ o)) (WordIdx dQ (qInpQ ρ o)) K) (y : J₀)
    (hblk : ∀ c, HEq (blkQu (qCouponCode (T := Tb) g c)) (forgetBlk (N := N) (Bf t) c))
    (hmat : ∀ c, HEq (M (qCouponCode (T := Tb) g c))
      (qRefMat ρ roleOf tagTr lineR (List.ofFn t, List.ofFn t) (Bf t) (hsupp t) y c))
    (groups : List (Group N W)) (j : ℕ) {w : List (CompiledLetter N)}
    (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, eb⟩)
    {W' : List (Fin Tb.letters)} (hW : w.map ρ.letter = W') :
    DetV blkQu M (qCopyE ρ g hg (castP rfl hW (decorateL (compiledRefsL ρ cfg groups)
        (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ eb) 0 0)))
      (atLabel y) (wiresPath (tagSteps tagTr) (codeTrOf lineR) y
        ((prefixStateL ρ cfg groups j).2.2.1.map (refLab (List.ofFn t, List.ofFn t)))) := by
  have h0 : DetAt (forgetBlk (N := N) (Bf t)) (decorateL (compiledRefsL ρ cfg groups)
      (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ eb) 0 0) (atLabel y)
      (wiresPath (tagSteps tagTr) (codeTrOf lineR) y
        ((prefixStateL ρ cfg groups j).2.2.1.map (refLab (List.ofFn t, List.ofFn t))))
      (PExpr.value dQ (qRefMat ρ roleOf tagTr lineR (List.ofFn t, List.ofFn t) (Bf t) (hsupp t) y)
        (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ eb) 0 0)) :=
    fun q' yy _ => lvalB_prefix_state_ref ρ roleOf tagTr lineR _ (Bf t) (hsupp t) y hinj cfg groups j eb hb q' yy
  have h1 := detAt_castP_wires (forgetBlk (N := N) (Bf t)) (tagSteps tagTr) (codeTrOf lineR) hW _ (atLabel y) y _
    (qRefMat ρ roleOf tagTr lineR (List.ofFn t, List.ofFn t) (Bf t) (hsupp t) y) h0
  have hat : ∀ c, lvalB blkQu (castP (qInpQ_coupon ρ g hg c) (qOutQ_coupon ρ g hg c) (.atom (qCouponCode g c))) =
      lvalB (forgetBlk (N := N) (Bf t)) (.atom c) := fun c =>
    eq_of_heq ((lvalB_castP_heq blkQu _ _ _).trans (lvalB_atom_heq blkQu (forgetBlk (N := N) (Bf t)) _ c
      (qInpQ_coupon ρ g hg c) (qOutQ_coupon ρ g hg c) (hblk c)))
  have hatv : ∀ c, PExpr.value dQ M (castP (qInpQ_coupon ρ g hg c) (qOutQ_coupon ρ g hg c)
      (.atom (qCouponCode g c))) = qRefMat ρ roleOf tagTr lineR (List.ofFn t, List.ofFn t) (Bf t) (hsupp t) y c :=
    fun c => eq_of_heq ((value_castP_heq M _ _ _).trans (hmat c))
  intro q i k
  rw [lvalB_mapAtomsG (forgetBlk (N := N) (Bf t)) blkQu (qCouponCode g) (qInpQ_coupon ρ g hg)
    (qOutQ_coupon ρ g hg) hat, value_mapAtomsG M _ (qCouponCode g) (qInpQ_coupon ρ g hg) (qOutQ_coupon ρ g hg) hatv]
  exact h1 q i k

/-- **The cups and caps of a rotation have their blocks at the labels of the walk** when their local matrices are
their blocks at the label paths of their label references (`hcup`, `hcap`), the walk on the rotated letters reads their
label references at the second tuple, and the exterior is the label back over the bent rotated letters from the label
after the wires `ctx`. -/
theorem qRotLocal_of (za zb : List (Fin D)) (ctx : List (LabRef (1 + 2 * N)))
    (Ms : List (CompiledLetter N × LabRef (1 + 2 * N))) (vs : List (LabVal D (1 + 2 * N))) (e : J₀ ≃ J₀)
    (mat : J₀ → ∀ o : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N),
      Matrix (WordIdx dQ (qOutQ ρ o)) (WordIdx dQ (qInpQ ρ o)) K)
    (hvs : vs.take Ms.length = (Ms.map Prod.snd).map (refLab (zb, zb)))
    (he : ∀ x, e x = wiresLabel (tagSteps tagTr) (codeTrOf lineR)
      (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x (ctx.map (refLab (za, zb))))
      ((bentLabs (Ms.map Prod.snd)).map (refLab (zb, zb))))
    (hcup : ∀ x rest (xi : CompiledLetter N × LabRef (1 + 2 * N)),
      PExpr.value dQ (mat x) (castP (qInpQ_cup ρ ctx rest xi) (qOutQ_cup ρ ctx rest xi)
        (.atom (qCupCode ρ false ctx rest xi))) = fun j k =>
        lvalB blkQu (castP (qInpQ_cup ρ ctx rest xi) (qOutQ_cup ρ ctx rest xi) (.atom (qCupCode ρ false ctx rest xi)))
          (wiresPath (tagSteps tagTr) (codeTrOf lineR) (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x
            ((ctx ++ bentLabs (rest.map Prod.snd)).map (refLab (za, zb)))) ([revLab xi.2, xi.2].map (refLab (za, zb))),
            j)
          (atLabel (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x
            ((ctx ++ bentLabs (rest.map Prod.snd)).map (refLab (za, zb)))), k))
    (hcap : ∀ x rest (xi : CompiledLetter N × LabRef (1 + 2 * N)),
      PExpr.value dQ (mat x) (castP (qInpQ_cap ρ ctx rest xi) (qOutQ_cap ρ ctx rest xi)
        (.atom (qCupCode ρ true ctx rest xi))) = fun j k =>
        lvalB blkQu (castP (qInpQ_cap ρ ctx rest xi) (qOutQ_cap ρ ctx rest xi) (.atom (qCupCode ρ true ctx rest xi)))
          (atLabel (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x
            ((ctx ++ bentLabs (rest.map Prod.snd)).map (refLab (za, zb)))), j)
          (wiresPath (tagSteps tagTr) (codeTrOf lineR) (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x
            ((ctx ++ bentLabs (rest.map Prod.snd)).map (refLab (za, zb)))) ([revLab xi.2, xi.2].map (refLab (za, zb))),
            k)) :
    QRotLocal ρ blkQu (tagSteps tagTr) (codeTrOf lineR) ctx (qWhichX true Ms) vs e mat := by
  -- the labels of the letter `i`
  have key : ∀ x i (hi : i < (qWhichX true Ms).length) (hi' : i < (Ms.map Prod.snd).length),
      wiresLabel (tagSteps tagTr) (codeTrOf lineR) x
          ((ctx ++ bentLabs (((qWhichX true Ms).drop (i + 1)).map Prod.snd)).map (refLab (za, zb))) =
        wiresLabel (tagSteps tagTr) (codeTrOf lineR) (e x) (vs.take (i + 1)) ∧
      ([revLab (qWhichX true Ms)[i].2, (qWhichX true Ms)[i].2].map (refLab (za, zb)) =
        [revVal (refLab (zb, zb) (Ms.map Prod.snd)[i]), refLab (zb, zb) (Ms.map Prod.snd)[i]]) ∧
      wiresLabel (tagSteps tagTr) (codeTrOf lineR) (e x) (vs.take i) =
        wiresLabel (tagSteps tagTr) (codeTrOf lineR) (wiresLabel (tagSteps tagTr) (codeTrOf lineR) (e x)
          (vs.take (i + 1))) [revVal (refLab (zb, zb) (Ms.map Prod.snd)[i])] := by
    intro x i hi hi'
    have hrl := rot_labels (tagSteps tagTr) (codeTrOf lineR)
      (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x (ctx.map (refLab (za, zb)))) (Ms.map Prod.snd) (zb, zb) i hi'
    have hv1 : vs.take (i + 1) = ((Ms.map Prod.snd).take (i + 1)).map (refLab (zb, zb)) := by
      have : i + 1 ≤ Ms.length := by simpa using hi'
      rw [show vs.take (i + 1) = (vs.take Ms.length).take (i + 1) by rw [List.take_take, Nat.min_eq_left this],
        hvs, List.map_take]
    have hv0 : vs.take i = ((Ms.map Prod.snd).take i).map (refLab (zb, zb)) := by
      have : i ≤ Ms.length := by simp at hi'; omega
      rw [show vs.take i = (vs.take Ms.length).take i by rw [List.take_take, Nat.min_eq_left this],
        hvs, List.map_take]
    have hst : wiresLabel (tagSteps tagTr) (codeTrOf lineR) x
        ((ctx ++ bentLabs (((qWhichX true Ms).drop (i + 1)).map Prod.snd)).map (refLab (za, zb))) =
        wiresLabel (tagSteps tagTr) (codeTrOf lineR)
          (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x (ctx.map (refLab (za, zb))))
          ((bentLabs ((Ms.map Prod.snd).drop (i + 1))).map (refLab (zb, zb))) := by
      rw [List.map_append, wiresLabel_append, qWhichX, ← List.map_drop, List.map_map,
        show (Prod.snd ∘ fun p : CompiledLetter N × LabRef (1 + 2 * N) => (p.1, whichLabRef true p.2)) =
          whichLabRef true ∘ Prod.snd from rfl, ← List.map_map, bentLabs_which, List.map_map, ← List.map_drop]
      congr 1
      refine List.map_congr_left fun r _ => ?_
      simp only [Function.comp_apply, refLab_whichLabRef, whichPair, ite_true]
    refine ⟨?_, ?_, ?_⟩
    · rw [hst, hv1, he, hrl.1]
    · simp only [qWhichX, List.getElem_map, List.map_cons, List.map_nil, refLab_revLab, refLab_whichLabRef,
        whichPair, ite_true]
    · rw [hv0, hv1, he, hrl.2, hrl.1]
  refine ⟨fun x i hi => ?_, fun x i hi => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := key x i hi (by simpa [qWhichX] using hi)
    rw [hcup, h1, h2, wiresPath_cup, ← h3]
  · obtain ⟨h1, h2, h3⟩ := key x i hi (by simpa [qWhichX] using hi)
    rw [hcap, h1, h2, wiresPath_cup, ← h3]

include hinj in
/-- **The labelled four-copy expression of a group step has, at every exterior label, its value at local matrices**
(Lemma 17.26) which on the codes of the copies are the local matrices of their label references, the copy
reading the first tuple from the exterior label and the copies reading the second from the label reached over the
wires to their left, and on the cups and caps their blocks at the label paths of their label references, on tuples
agreeing at the key of the step; the codes have the blocks of the forgotten atoms at the tuples they read, and the
exchanged codes the conjugate transposed blocks and local matrices. -/
theorem lvalB_qCmpExpr_local (σ : K →+* K) (a b : Fin kt → Fin D)
    (matQ : J₀ → ∀ o : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N),
      Matrix (WordIdx dQ (qOutQ ρ o)) (WordIdx dQ (qInpQ ρ o)) K)
    (hswU : ∀ o, HEq (blkQu (qSwap o)) (fun (q : Path J₀ (qOutQ ρ o)) (p : Path J₀ (qInpQ ρ o)) =>
      (blkQu o p q)ᵀ.map σ))
    (hswM : ∀ x o, HEq (matQ x (qSwap o)) ((matQ x o)ᵀ.map σ))
    (hB0 : ∀ c, HEq (blkQu (qCouponCode (T := Tb) (qWhichAtom false) c)) (forgetBlk (N := N) (Bf a) c))
    (hBT : ∀ ctx c, HEq (blkQu (qCouponCode (T := Tb) (fun c' => qPrependAtom ctx (qWhichAtom true c')) c))
      (forgetBlk (N := N) (Bf b) c))
    (hM0 : ∀ x c, HEq (matQ x (qCouponCode (T := Tb) (qWhichAtom false) c))
      (qRefMat ρ roleOf tagTr lineR (List.ofFn a, List.ofFn a) (Bf a) (hsupp a) x c))
    (hMT : ∀ x ctx c, HEq (matQ x (qCouponCode (T := Tb) (fun c' => qPrependAtom ctx (qWhichAtom true c')) c))
      (qRefMat ρ roleOf tagTr lineR (List.ofFn b, List.ofFn b) (Bf b) (hsupp b)
        (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x (ctx.map (refLab (List.ofFn a, List.ofFn b)))) c))
    (hcup : ∀ x ctx rest (xi : CompiledLetter N × LabRef (1 + 2 * N)),
      PExpr.value dQ (matQ x) (castP (qInpQ_cup ρ ctx rest xi) (qOutQ_cup ρ ctx rest xi)
        (.atom (qCupCode ρ false ctx rest xi))) = fun j k =>
        lvalB blkQu (castP (qInpQ_cup ρ ctx rest xi) (qOutQ_cup ρ ctx rest xi) (.atom (qCupCode ρ false ctx rest xi)))
          (wiresPath (tagSteps tagTr) (codeTrOf lineR) (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x
            ((ctx ++ bentLabs (rest.map Prod.snd)).map (refLab (List.ofFn a, List.ofFn b))))
            ([revLab xi.2, xi.2].map (refLab (List.ofFn a, List.ofFn b))), j)
          (atLabel (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x
            ((ctx ++ bentLabs (rest.map Prod.snd)).map (refLab (List.ofFn a, List.ofFn b)))), k))
    (hcap : ∀ x ctx rest (xi : CompiledLetter N × LabRef (1 + 2 * N)),
      PExpr.value dQ (matQ x) (castP (qInpQ_cap ρ ctx rest xi) (qOutQ_cap ρ ctx rest xi)
        (.atom (qCupCode ρ true ctx rest xi))) = fun j k =>
        lvalB blkQu (castP (qInpQ_cap ρ ctx rest xi) (qOutQ_cap ρ ctx rest xi) (.atom (qCupCode ρ true ctx rest xi)))
          (atLabel (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x
            ((ctx ++ bentLabs (rest.map Prod.snd)).map (refLab (List.ofFn a, List.ofFn b)))), j)
          (wiresPath (tagSteps tagTr) (codeTrOf lineR) (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x
            ((ctx ++ bentLabs (rest.map Prod.snd)).map (refLab (List.ofFn a, List.ofFn b))))
            ([revLab xi.2, xi.2].map (refLab (List.ofFn a, List.ofFn b))), k))
    (groups : List (Group N W))
    (hrun : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some []) (j : ℕ) (g : Group N W)
    (hg : groups[j]? = some g) (l r : List (CompiledLetter N))
    (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) ((l ++ g.role.input ++ r).map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨l ++ g.role.input ++ r, eb⟩)
    (hlen : l.length = g.posOf)
    (hk : keyOf (groupKeyPos ρ cfg g (prefixStateL ρ cfg groups j)) a =
      keyOf (groupKeyPos ρ cfg g (prefixStateL ρ cfg groups j)) b) (x : J₀) :
    lvalB blkQu (qCmpExpr ρ ((qLegXs (l ++ g.role.input ++ r) (prefixStateL ρ cfg groups j).2.2.1).take g.posOf)
        (((qLegXs (l ++ g.role.input ++ r) (prefixStateL ρ cfg groups j).2.2.1).drop g.posOf).take
          g.role.input.length)
        ((l ++ g.role.input ++ r).drop (g.posOf + g.role.input.length))
        (castP rfl (congrArg (List.map ρ.letter) (qLegXs_split (l ++ g.role.input ++ r) _ _ _))
          (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ eb) 0 0)))
        (atLabel x, ()) (atLabel x, ()) =
      PExpr.value dQ (matQ x) (qCmpExpr ρ ((qLegXs (l ++ g.role.input ++ r) (prefixStateL ρ cfg groups j).2.2.1).take
          g.posOf)
        (((qLegXs (l ++ g.role.input ++ r) (prefixStateL ρ cfg groups j).2.2.1).drop g.posOf).take
          g.role.input.length)
        ((l ++ g.role.input ++ r).drop (g.posOf + g.role.input.length))
        (castP rfl (congrArg (List.map ρ.letter) (qLegXs_split (l ++ g.role.input ++ r) _ _ _))
          (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ eb) 0 0)))
        () () := by
  set tS := tagSteps (J₀ := J₀) tagTr with htS
  set cS := codeTrOf lineR with hcS
  set ls := (prefixStateL ρ cfg groups j).2.2.1 with hls
  set za := List.ofFn a with hza
  set zb := List.ofFn b with hzb
  -- the word of the prefix and its label references
  obtain ⟨w₁, w', hrA, -⟩ := run_prefix_group ρ groups hrun j g hg
  obtain ⟨e₁, hb₁⟩ := buildLayers_of_run ρ [.even] w₁ _ hrA
  have hw₁ : (l ++ g.role.input ++ r) = w₁ := by
    rw [hb] at hb₁
    exact congrArg Sigma.fst (Option.some.inj hb₁)
  have hr : runLayers ρ.words [.even] ((groups.take j).flatMap (Group.layers ρ.words)) =
      some (l ++ g.role.input ++ r) := by
    rw [hw₁]; exact hrA
  have hlsw : ls.length = (l ++ g.role.input ++ r).length :=
    length_layersStateSL_labs ρ cfg _ [.even] [(false, 0)] [codeLab unitTrCode] 0 _ hr rfl
  have hwl : (l ++ g.role.input ++ r).length = g.posOf + g.role.input.length + r.length := by
    simp only [List.length_append, hlen]
  have hsnd := map_snd_qLegXs _ ls hlsw
  set Lx := (qLegXs (l ++ g.role.input ++ r) ls).take g.posOf with hLx
  set Ux := ((qLegXs (l ++ g.role.input ++ r) ls).drop g.posOf).take g.role.input.length with hUx
  set r' := (l ++ g.role.input ++ r).drop (g.posOf + g.role.input.length) with hr'
  have hLs : Lx.map Prod.snd = ls.take g.posOf := by rw [hLx, List.map_take, hsnd]
  have hUs : Ux.map Prod.snd = (ls.drop g.posOf).take g.role.input.length := by
    rw [hUx, List.map_take, List.map_drop, hsnd]
  have hk1 : Lx.length = g.posOf := by
    simp only [hLx, List.length_take, qLegXs, List.length_mapIdx, hwl]; omega
  have hk2 : Ux.length = g.role.input.length := by
    simp only [hUx, List.length_take, List.length_drop, qLegXs, List.length_mapIdx, hwl]; omega
  have hk3 : r'.length = r.length := by
    simp only [hr', List.length_drop, hwl]; omega
  set vsA := ls.map (refLab (za, za)) with hvsA
  set vsB := ls.map (refLab (zb, zb)) with hvsB
  have hA : vsA.length = Lx.length + Ux.length + r'.length := by
    rw [hvsA, List.length_map, hlsw, hwl, hk1, hk2, hk3]
  have hB : vsB.length = Lx.length + Ux.length + r'.length := by
    rw [hvsB, List.length_map, hlsw, hwl, hk1, hk2, hk3]
  -- the walks on `L` and `U`
  have hTA : vsA.take Lx.length = (Lx.map Prod.snd).map (refLab (za, za)) := by
    rw [hk1, hLs, hvsA, List.map_take]
  have hTB : vsB.take Lx.length = (Lx.map Prod.snd).map (refLab (zb, zb)) := by
    rw [hk1, hLs, hvsB, List.map_take]
  have hU : (vsA.drop Lx.length).take Ux.length = (vsB.drop Lx.length).take Ux.length := by
    have h := inputLabs_eq_of_key ρ cfg a b g (prefixStateL ρ cfg groups j) ((keyOf_eq_iff _ a b).mp hk)
    rw [hk1, hk2, hvsA, hvsB, ← List.map_drop, ← List.map_take, ← List.map_drop, ← List.map_take]
    exact h
  have hUA : (vsA.drop Lx.length).take Ux.length = (Ux.map Prod.snd).map (refLab (za, za)) := by
    rw [hk1, hk2, hUs, hvsA, List.map_take, List.map_drop]
  have hUB : (vsB.drop Lx.length).take Ux.length = (Ux.map Prod.snd).map (refLab (zb, zb)) := by
    rw [hk1, hk2, hUs, hvsB, List.map_take, List.map_drop]
  have hTB2 : vsB.take (Lx.length + Ux.length) = ((Lx ++ Ux).map Prod.snd).map (refLab (zb, zb)) := by
    rw [List.take_add, hTB, hUB, List.map_append, List.map_append]
  -- the exteriors of the second and third copies
  set ctx₁ := (Lx.map Prod.snd).map (whichLabRef false) ++ bentLabs ((Lx.map Prod.snd).map (whichLabRef true))
    with hctx₁
  set ctx₂ := (Lx.map Prod.snd).map (whichLabRef false) ++ (Ux.map Prod.snd).map (whichLabRef true) ++
    bentLabs ((Lx.map Prod.snd ++ Ux.map Prod.snd).map (whichLabRef true)) with hctx₂
  set e₁' := wiresEquiv (Λ := J₀) tS cS (ctx₁.map (refLab (za, zb))) with he₁'
  set e₂' := wiresEquiv (Λ := J₀) tS cS (ctx₂.map (refLab (za, zb))) with he₂'
  have hwp : ∀ (bb : Bool) (S : List (LabRef (1 + 2 * N))), (S.map (whichLabRef bb)).map (refLab (za, zb)) =
      S.map (refLab (if bb then (zb, zb) else (za, za))) := fun bb S => by
    rw [map_refLab_which]; cases bb <;> rfl
  have hbp : ∀ (S : List (LabRef (1 + 2 * N))), (bentLabs (S.map (whichLabRef true))).map (refLab (za, zb)) =
      (bentLabs S).map (refLab (zb, zb)) := fun S => by
    rw [map_refLab_bent_which]; rfl
  have he₁ : ∀ y, e₁' y = wiresLabel tS cS (wiresLabel tS cS y
      (((Lx.map Prod.snd).map (whichLabRef false)).map (refLab (za, zb))))
      ((bentLabs (Lx.map Prod.snd)).map (refLab (zb, zb))) := fun y => by
    rw [he₁', wiresEquiv_apply, hctx₁, List.map_append, wiresLabel_append, hbp]
  have he₂ : ∀ y, e₂' y = wiresLabel tS cS (wiresLabel tS cS y
      (((Lx.map Prod.snd).map (whichLabRef false) ++ (Ux.map Prod.snd).map (whichLabRef true)).map
        (refLab (za, zb))))
      ((bentLabs ((Lx ++ Ux).map Prod.snd)).map (refLab (zb, zb))) := fun y => by
    rw [he₂', wiresEquiv_apply, hctx₂, List.map_append (f := refLab (za, zb)) (l₁ := _ ++ _), wiresLabel_append,
      List.map_append (f := Prod.snd) (l₁ := Lx) (l₂ := Ux), hbp]
  have hL1 : ∀ y, wiresLabel tS cS (e₁' y) (vsB.take Lx.length) = wiresLabel tS cS y (vsA.take Lx.length) := by
    intro y
    rw [he₁, hTB, wiresLabel_bentLabs, hTA, hwp]; rfl
  have hL2 : ∀ y, wiresLabel tS cS (e₂' y) (vsB.take (Lx.length + Ux.length)) =
      wiresLabel tS cS y (vsA.take (Lx.length + Ux.length)) := by
    intro y
    rw [he₂, hTB2, List.map_append (f := Prod.snd) (l₁ := Lx) (l₂ := Ux)]
    rw [show ((Lx.map Prod.snd ++ Ux.map Prod.snd).map (refLab (zb, zb))) =
      (Lx.map Prod.snd ++ Ux.map Prod.snd).map (refLab (zb, zb)) from rfl, wiresLabel_bentLabs, List.take_add, hTA,
      hU, hUB, List.map_append, hwp, hwp]
    rfl
  refine lvalB_closed_of_detV blkQu (matQ x) (detV_qCmpExpr ρ σ blkQu tS cS Lx Ux r' _ matQ vsA vsB hA hB e₁' e₂'
    (lvalB_swap_of_heq σ blkQu qSwap (qInpQ_swap ρ) (qOutQ_swap ρ) hswU)
    (fun y => value_swap_of_heq σ (matQ y) qSwap (qInpQ_swap ρ) (qOutQ_swap ρ) (hswM y))
    (fun y => detV_qCopy ρ roleOf hinj tagTr lineR Bf hsupp cfg blkQu a (qWhichAtom false) (qWhichAtom_fst false)
      (matQ y) y hB0 (hM0 y) groups j eb hb _)
    (fun y => detV_qCopy ρ roleOf hinj tagTr lineR Bf hsupp cfg blkQu b _ (qPrependWhich_fst _ true)
      (matQ y) (e₁' y) (hBT ctx₁) (hMT y ctx₁) groups j eb hb _)
    (fun y => detV_qCopy ρ roleOf hinj tagTr lineR Bf hsupp cfg blkQu b _ (qPrependWhich_fst _ true)
      (matQ y) (e₂' y) (hBT ctx₂) (hMT y ctx₂) groups j eb hb _)
    (qRotLocal_of ρ tagTr lineR blkQu za zb _ Lx vsB e₁' matQ hTB he₁ (hcup · _) (hcap · _))
    (qRotLocal_of ρ tagTr lineR blkQu za zb _ (Lx ++ Ux) vsB e₂' matQ (by rw [List.length_append]; exact hTB2) he₂
      (hcup · _) (hcap · _))
    hL1 hL2 hU x)

/-- **The local data of the comparison of a group at two tuples**: the exchanged codes have the conjugate transposed
blocks and local matrices; the codes of the first copy have the blocks of the forgotten atoms at the first tuple and
the local matrices of their label references from the exterior label; the codes of the other copies have the blocks
at the second tuple and the local matrices of their label references from the label after the wires to their left;
the cups and caps have as local matrices their blocks at the label paths of their label references. -/
structure QCmpLocal (σ : K →+* K) (a b : Fin kt → Fin D)
    (matQ : J₀ → ∀ o : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N),
      Matrix (WordIdx dQ (qOutQ ρ o)) (WordIdx dQ (qInpQ ρ o)) K) : Prop where
  swapB : ∀ o, HEq (blkQu (qSwap o)) (fun (q : Path J₀ (qOutQ ρ o)) (p : Path J₀ (qInpQ ρ o)) =>
    (blkQu o p q)ᵀ.map σ)
  swapM : ∀ x o, HEq (matQ x (qSwap o)) ((matQ x o)ᵀ.map σ)
  copyB0 : ∀ c, HEq (blkQu (qCouponCode (T := Tb) (qWhichAtom false) c)) (forgetBlk (N := N) (Bf a) c)
  copyBT : ∀ ctx c, HEq (blkQu (qCouponCode (T := Tb) (fun c' => qPrependAtom ctx (qWhichAtom true c')) c))
    (forgetBlk (N := N) (Bf b) c)
  copyM0 : ∀ x c, HEq (matQ x (qCouponCode (T := Tb) (qWhichAtom false) c))
    (qRefMat ρ roleOf tagTr lineR (List.ofFn a, List.ofFn a) (Bf a) (hsupp a) x c)
  copyMT : ∀ x ctx c, HEq (matQ x (qCouponCode (T := Tb) (fun c' => qPrependAtom ctx (qWhichAtom true c')) c))
    (qRefMat ρ roleOf tagTr lineR (List.ofFn b, List.ofFn b) (Bf b) (hsupp b)
      (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x (ctx.map (refLab (List.ofFn a, List.ofFn b)))) c)
  cup : ∀ x ctx rest (xi : CompiledLetter N × LabRef (1 + 2 * N)),
    PExpr.value dQ (matQ x) (castP (qInpQ_cup ρ ctx rest xi) (qOutQ_cup ρ ctx rest xi)
      (.atom (qCupCode ρ false ctx rest xi))) = fun j k =>
      lvalB blkQu (castP (qInpQ_cup ρ ctx rest xi) (qOutQ_cup ρ ctx rest xi) (.atom (qCupCode ρ false ctx rest xi)))
        (wiresPath (tagSteps tagTr) (codeTrOf lineR) (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x
          ((ctx ++ bentLabs (rest.map Prod.snd)).map (refLab (List.ofFn a, List.ofFn b))))
          ([revLab xi.2, xi.2].map (refLab (List.ofFn a, List.ofFn b))), j)
        (atLabel (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x
          ((ctx ++ bentLabs (rest.map Prod.snd)).map (refLab (List.ofFn a, List.ofFn b)))), k)
  cap : ∀ x ctx rest (xi : CompiledLetter N × LabRef (1 + 2 * N)),
    PExpr.value dQ (matQ x) (castP (qInpQ_cap ρ ctx rest xi) (qOutQ_cap ρ ctx rest xi)
      (.atom (qCupCode ρ true ctx rest xi))) = fun j k =>
      lvalB blkQu (castP (qInpQ_cap ρ ctx rest xi) (qOutQ_cap ρ ctx rest xi) (.atom (qCupCode ρ true ctx rest xi)))
        (atLabel (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x
          ((ctx ++ bentLabs (rest.map Prod.snd)).map (refLab (List.ofFn a, List.ofFn b)))), j)
        (wiresPath (tagSteps tagTr) (codeTrOf lineR) (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x
          ((ctx ++ bentLabs (rest.map Prod.snd)).map (refLab (List.ofFn a, List.ofFn b))))
          ([revLab xi.2, xi.2].map (refLab (List.ofFn a, List.ofFn b))), k)

end Copies

/-! ## The reads of the comparison templates -/

section Reads

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation}
  {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W) (roleOf : Fin Tb.signature.coupons → CompiledRole N W)
  (hinj : ∀ k, roleOf (ρ.coupon k) = k) [NeZero Tb.letters]
  {D : ℕ} [NeZero D] (tagTr : Fin D → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  {nJ : ℕ} (eJ : J₀ ≃ Fin nJ)
  {dQ dB : Fin Tb.letters → ℕ} (emb : ∀ x, Fin (dQ x) → Fin (dB x)) (hemb : ∀ x, Function.Injective (emb x))
  {kt : ℕ}
  (Mo : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx dB ((withReaders Tb.signature).output a.1)) (WordIdx dB ((withReaders Tb.signature).input a.1)) L.K)
  (Bf : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx dQ ((withReaders Tb.signature).output a.1)) (WordIdx dQ ((withReaders Tb.signature).input a.1)) L.K)
  (hMo : ∀ t, Mo t = padBlk emb (Bf t))
  (hsupp : ∀ t a p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p ≠ some q →
    Bf t a p q = 0)
  {m R : ℕ} [NeZero R] (codeLetter : Fin m → Fin 4 → Fin m)
  {sdT : ℕ} [NeZero sdT] (par : Fin sdT → ZMod 2) (Tab : Fin m → Matrix (Fin sdT) (Fin sdT) L.K)
  (s nb : Fin Tb.letters → ℕ) (hs : ∀ x, 0 < s x)
  (hsdT : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y))
  (qT : Bool × Fin ((withReaders Tb.signature).coupons + Tb.letters) → List (LocalEntry m R × Bool))
  (tabQ : Program (Fin nJ × (Fin R × Fin ((withReaders Tb.signature).coupons + Tb.letters) × ConfigL D (1 + 2 * N)))
    (Fin m × ZMod 2) (cellLAtBits R ((withReaders Tb.signature).coupons + Tb.letters) D (1 + 2 * N) nJ)
    (prodBitEncoding (finBitEncoding m) zBits))
  (qCellF : Bool → Fin ((withReaders Tb.signature).coupons + Tb.letters) → Config D → J₀ →
    LabVal D (1 + 2 * N) → LabVal D (1 + 2 * N) → QLocal)
  (offQ : Program ((Fin nJ × (List (Fin D) × List (Fin D))) × QCode (withReaders Tb.signature).coupons Tb.letters
      (1 + 2 * N)) (List (Option (Fin 2)))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D))
      (qCodeEnc (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))) qOffBits)
  (pinQ : Program ((Fin nJ × (List (Fin D) × List (Fin D))) × QCode (withReaders Tb.signature).coupons Tb.letters
      (1 + 2 * N)) (Option (Fin 2))
    (prodBitEncoding (prodBitEncoding (finBitEncoding nJ) (tuplesBits D))
      (qCodeEnc (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))) (optionBitEncoding (finBitEncoding 2)))
  (χK : Bool → Fin ((withReaders Tb.signature).coupons + Tb.letters) → List (ZMod 2))
  (ιq : L.K) (hι : ιq ^ 2 = -1) (σ : L.K →+* L.K)
  (blkQu : (Fin kt → Fin D) → (Fin kt → Fin D) →
    ∀ o : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N), Path J₀ (qInpQ ρ o) →
      Path J₀ (qOutQ ρ o) → Matrix (WordIdx dQ (qOutQ ρ o)) (WordIdx dQ (qInpQ ρ o)) L.K)
  (matQ : (Fin kt → Fin D) → (Fin kt → Fin D) → J₀ →
    ∀ o : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N),
      Matrix (WordIdx dQ (qOutQ ρ o)) (WordIdx dQ (qInpQ ρ o)) L.K)

include hMo in
/-- The padded codes of the first copy have the blocks of the forgotten atoms at the first tuple (the hypothesis
`hcoupF` of `qCapLinks_reads`). -/
theorem qPad_hcoupF (a b : Fin kt → Fin D)
    (h : ∀ c, HEq (blkQu a b (qCouponCode (T := Tb) (qWhichAtom false) c)) (forgetBlk (N := N) (Bf a) c))
    (c : RefAtomL (withReaders Tb.signature) (1 + 2 * N)) :
    HEq (lvalB (padBlk emb (blkQu a b)) (.atom (qCouponCode (T := Tb) (qWhichAtom false) c)))
      (lvalB (fun c' => Mo a (forgetL c'))
        (PExpr.atom (inp := fun c' : RefAtomL (withReaders Tb.signature) (1 + 2 * N) =>
          (withReaders Tb.signature).input c'.1) (out := fun c' => (withReaders Tb.signature).output c'.1) c)) := by
  rw [mo_forget emb Mo Bf hMo]
  exact lvalB_atom_heq _ _ _ c (qInpQ_coupon ρ _ (qWhichAtom_fst false) c) (qOutQ_coupon ρ _ (qWhichAtom_fst false) c)
    (padBlk_heq emb (blkQu a b) (forgetBlk (N := N) (Bf a)) _ c (qInpQ_coupon ρ _ (qWhichAtom_fst false) c)
      (qOutQ_coupon ρ _ (qWhichAtom_fst false) c) (h c))

include hMo in
/-- The padded codes of the other copies have the blocks of the forgotten atoms at the second tuple (the hypothesis
`hcoupT` of `qCapLinks_reads`). -/
theorem qPad_hcoupT (a b : Fin kt → Fin D)
    (h : ∀ ctx c, HEq (blkQu a b (qCouponCode (T := Tb) (fun c' => qPrependAtom ctx (qWhichAtom true c')) c))
      (forgetBlk (N := N) (Bf b) c)) (ctx : List (LabRef (1 + 2 * N)))
    (c : RefAtomL (withReaders Tb.signature) (1 + 2 * N)) :
    HEq (lvalB (padBlk emb (blkQu a b))
        (.atom (qCouponCode (T := Tb) (fun c' => qPrependAtom ctx (qWhichAtom true c')) c)))
      (lvalB (fun c' => Mo b (forgetL c'))
        (PExpr.atom (inp := fun c' : RefAtomL (withReaders Tb.signature) (1 + 2 * N) =>
          (withReaders Tb.signature).input c'.1) (out := fun c' => (withReaders Tb.signature).output c'.1) c)) := by
  rw [mo_forget emb Mo Bf hMo]
  exact lvalB_atom_heq _ _ _ c (qInpQ_coupon ρ _ (qPrependWhich_fst ctx true) c)
    (qOutQ_coupon ρ _ (qPrependWhich_fst ctx true) c)
    (padBlk_heq emb (blkQu a b) (forgetBlk (N := N) (Bf b)) _ c (qInpQ_coupon ρ _ (qPrependWhich_fst ctx true) c)
      (qOutQ_coupon ρ _ (qPrependWhich_fst ctx true) c) (h ctx c))

/-- The padded exchanged codes have the conjugate transposed blocks (the hypothesis `hsw` of `qCapLinks_reads`). -/
theorem qPad_hsw (a b : Fin kt → Fin D)
    (h : ∀ o, HEq (blkQu a b (qSwap o)) (fun (q : Path J₀ (qOutQ ρ o)) (p : Path J₀ (qInpQ ρ o)) =>
      (blkQu a b o p q)ᵀ.map σ)) (o : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N)) :
    HEq (lvalB (padBlk emb (blkQu a b)) (.atom (qSwap o))) ((lvalB (padBlk emb (blkQu a b)) (.atom o))ᵀ.map σ) := by
  have h1 := padBlk_swap_heq emb σ (blkQu a b) qSwap (qInpQ_swap ρ) (qOutQ_swap ρ) h o
  show HEq (atomLval _ _ (padBlk emb (blkQu a b) (qSwap o))) ((atomLval _ _ (padBlk emb (blkQu a b) o))ᵀ.map σ)
  rw [← atomLval_conj]
  exact atomLval_heq (qInpQ_swap ρ o) (qOutQ_swap ρ o) h1

end Reads

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
