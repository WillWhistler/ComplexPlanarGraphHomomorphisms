module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.KeyedFibreFacts
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ProjDiag

/-!
# The blocks of the guarded roles at the tags of their configurations

At a pair of labels and a transition the arrays are projected to the selected input and output (Lemma 17.27).
The configured family of a guarded role reads the tags of its readers only through its configuration, so at every
tuple of tags it is the family at the canonical tuple of its configuration (`cfgFamily_canon`); its block at a
configuration and the label of the left face (`guardBlk`) sits between that label and the end of the steps of its
input (`endOf`). Where the law holds, the fibre block at the tags is this block (`guard_blk`); a nonzero entry has
its output in the row support and its input in the column support of the projectors of the readers
(`cfgFamily_ports`, `InSupp`), so when the projectors step the labels of the coordinates in their supports the
nonzero entries fit the label paths of the law (`guard_fit`) and the fibre block vanishes off the law (`guard_law`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

/-! ## The canonical configuration -/

section Canon

variable {d : ℕ} [NeZero d]

/-- **The tags of a configuration as a list.** -/
def cfgList (τ : Config d) : List (Fin d) := [τ.1, τ.2.1, τ.2.2]

/-- **The references of the canonical configuration**: the three tags of the list in order. -/
def refs₀ : TagRefs := ((false, 0), (false, 1), (false, 2))

end Canon

/-! ## Steps with all transitions prescribed -/

section Steps

variable {J₀ : Type}

/-- **The end of prescribed steps from a label.** -/
def stepEnd : List (Option (Equiv.Perm J₀)) → J₀ → J₀
  | [], a => a
  | c :: cs, a => stepEnd cs ((c.getD 1) • a)

/-- A label sequence with all its steps prescribed ends at the end of the steps from its first label. -/
theorem stepsOK_end : ∀ (cs : List (Option (Equiv.Perm J₀))) (g : ℕ → J₀), (∀ c ∈ cs, c.isSome) →
    StepsOK cs g → g cs.length = stepEnd cs (g 0)
  | [], _, _, _ => rfl
  | c :: cs, g, hs, ⟨h1, h2⟩ => by
    obtain ⟨h, rfl⟩ := Option.isSome_iff_exists.mp (hs c List.mem_cons_self)
    have e := stepsOK_end cs (fun i => g (i + 1)) (fun c hc => hs c (List.mem_cons_of_mem _ hc)) h2
    simp only [zero_add] at e
    rw [List.length_cons, e, h1 h rfl]
    rfl

end Steps

/-! ## Products and projectors -/

/-- A nonzero entry of a product `A X Bᴴ` has nonzero entries in its row of `A` and in its column of `B`. -/
theorem exists_ne_of_mul_conj_ne {m₁ m₂ m₃ m₄ : Type} [Fintype m₂] [Fintype m₃] {A : Matrix m₁ m₂ ℂ}
    {X : Matrix m₂ m₃ ℂ} {B : Matrix m₄ m₃ ℂ} {o : m₁} {i : m₄} (h : (A * X * Bᴴ) o i ≠ 0) :
    (∃ ξ, A o ξ ≠ 0) ∧ ∃ ξ, B i ξ ≠ 0 := by
  rw [Matrix.mul_apply] at h
  obtain ⟨η, -, hη⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := left_ne_zero_of_mul hη
  rw [Matrix.mul_apply] at h1
  obtain ⟨ξ, -, hξ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  refine ⟨⟨ξ, left_ne_zero_of_mul hξ⟩, ⟨η, fun h0 => ?_⟩⟩
  apply right_ne_zero_of_mul hη
  simp [Matrix.conjTranspose_apply, h0]

/-- **A coordinate in the support of a square matrix**: the index of a nonzero entry in its row or in its column. -/
def InSupp {m : Type} (M : Matrix m m ℂ) (s : m) : Prop := ∃ s', M s s' ≠ 0 ∨ M s' s ≠ 0

/-- A tuple in the support of an operator by position on a nonempty word has its first coordinate in the support of
the first matrix and the others in the support of the operator of the shifted family. -/
theorem inSupp_posOp_cons {n : ℕ} {dim : Fin n → ℕ} {x : Fin n} {w : List (Fin n)} {P : PosFam dim}
    {t : Fin (dim x)} {u : WordIdx dim w} (h : InSupp (posOp (x :: w) P) ((t, u) : WordIdx dim (x :: w))) :
    InSupp (P 0 x) t ∧ InSupp (posOp w (PosFam.shift 1 P)) u := by
  obtain ⟨⟨t', u'⟩, h | h⟩ := h
  · rw [posOp_cons_apply] at h
    exact ⟨⟨t', Or.inl (left_ne_zero_of_mul h)⟩, ⟨u', Or.inl (right_ne_zero_of_mul h)⟩⟩
  · rw [posOp_cons_apply] at h
    exact ⟨⟨t', Or.inr (left_ne_zero_of_mul h)⟩, ⟨u', Or.inr (right_ne_zero_of_mul h)⟩⟩

section PosSteps

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)
  {Gl : Type} [_root_.Group Gl] [MulAction Gl J₀]

/-- **A tuple fitting a path in the support of the projectors of a family by position has the steps they
prescribe**: when at every position with a prescribed step the projector there steps the labels of the coordinates in
its support by it. -/
theorem stepsOK_of_posOp : ∀ (w : List (Fin n)) (P : PosFam (pdim Φ σ)) (cs : List (Option Gl)) (p : Path J₀ w)
    (i : WordIdx (pdim Φ σ) w), cs.length = w.length →
    (∀ m (hm : m < w.length) (h : Gl), cs[m]? = some (some h) → ∀ s, InSupp (P m (w.get ⟨m, hm⟩)) s →
      (coordLabels Φ σ (w.get ⟨m, hm⟩) s).2 = h • (coordLabels Φ σ (w.get ⟨m, hm⟩) s).1) →
    LabelsFit Φ σ w p i → InSupp (posOp w P) i → StepsOK cs (lab p)
  | [], _, cs, _, _, hl, _, _, _ => by
    obtain rfl : cs = [] := List.eq_nil_of_length_eq_zero hl
    trivial
  | x :: w, P, cs, p, i, hl, hst, hfit, hne => by
    obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    obtain ⟨i₁, i₂⟩ := i
    obtain ⟨hne₁, hne₂⟩ := inSupp_posOp_cons hne
    refine ⟨fun h hc => ?_, ?_⟩
    · have e := hst 0 (by simp) h (by simp [hc]) i₁ hne₁
      have e' : (coordLabels Φ σ x i₁).2 = h • (coordLabels Φ σ x i₁).1 := e
      rw [hfit.1] at e'
      have h1 : lab p 1 = p (Fin.succ 0) := by simp [lab]
      rw [h1, lab_zero]
      exact e'
    · have ih := stepsOK_of_posOp w (PosFam.shift 1 P) cs (fun j => p j.succ) i₂ (by simpa using hl)
        (fun m hm h hc s hs => hst (m + 1) (by simp; omega) h (by simpa using hc) s hs) hfit.2 hne₂
      exact (stepsOK_congr cs _ _ fun j hj => lab_succ p j (by simp at hl; omega)).1 ih

/-- `stepsOK_of_posOp` along an equality of words, with the prescribed steps read on the second word. -/
theorem stepsOK_of_posOp_eq {w w' : List (Fin n)} (hw : w = w') (P : PosFam (pdim Φ σ)) (cs : List (Option Gl))
    (p : Path J₀ w) (i : WordIdx (pdim Φ σ) w) (hl : cs.length = w'.length)
    (hst : ∀ m (hm : m < w'.length) (h : Gl), cs[m]? = some (some h) → ∀ s, InSupp (P m (w'.get ⟨m, hm⟩)) s →
      (coordLabels Φ σ (w'.get ⟨m, hm⟩) s).2 = h • (coordLabels Φ σ (w'.get ⟨m, hm⟩) s).1)
    (hfit : LabelsFit Φ σ w p i) (hne : InSupp (posOp w P) i) : StepsOK cs (lab p) := by
  subst hw
  exact stepsOK_of_posOp Φ σ w P cs p i hl hst hfit hne

end PosSteps

/-! ## The configured family at the canonical configuration -/

section Proj

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {Lt : Type} {F : Alphabet Lt} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Lt → Prop} {reader : ∀ W : Word Lt, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (σL : Fin T.letters → Lt)
  {d : ℕ} [NeZero d] (Pt Pg : ∀ x : Fin T.letters, Fin d → Matrix (Fin (pdim Φ σL x)) (Fin (pdim Φ σL x)) ℂ)

/-- **The projectors of the readers at a list of tags**: the reader at the `t`-th tag projects onto the `t`-th tag. -/
abbrev ptAt (z : List (Fin d)) : ∀ x : Fin T.letters, ℕ → Matrix (Fin (pdim Φ σL x)) (Fin (pdim Φ σL x)) ℂ :=
  fun x t => Pt x (z.getD t 0)

/-- Projectors of reader layers agree when they agree at every tag read. -/
theorem portProj_congr₂ (P P' : ∀ x : Fin T.letters, ℕ → Matrix (Fin (pdim Φ σL x)) (Fin (pdim Φ σL x)) ℂ) :
    ∀ (Ls : List (Layer N W)) {tg tg' : ℕ → ℕ}, (∀ m, projAt P (tg m) = projAt P' (tg' m)) →
      portProj P Ls tg = portProj P' Ls tg'
  | [], _, _, _ => rfl
  | ℓ :: Ls, tg, tg', h => by
    show PosFam.single ℓ.pos (projAt P (tg 0)) * portProj P Ls (fun m => tg (m + 1)) =
      PosFam.single ℓ.pos (projAt P' (tg' 0)) * portProj P' Ls (fun m => tg' (m + 1))
    rw [h 0, portProj_congr₂ P P' Ls (fun m => h (m + 1))]

/-- The projector read by the `m`-th reference at a tuple of tags is the one read at the canonical tuple of the
configuration. -/
theorem projAt_ptAt_refIdxTag (z : List (Fin d)) (refs : TagRefs) (m : ℕ) :
    projAt (ptAt Φ σL Pt z) (refIdxTag refs m) =
      projAt (ptAt Φ σL Pt (cfgList (refConfig (z, z) refs))) (refIdxTag refs₀ m) := by
  funext x
  rcases m with _ | _ | m <;> simp [projAt, ptAt, refIdxTag, refs₀, cfgList, refConfig, refTag]

/-- The projectors a role is read between, read by the `m`-th reference at a tuple of tags, are those read at the
canonical tuple of the configuration. -/
theorem projAt_roleProj_refIdxTag (kr : CompiledRole N W) (z : List (Fin d)) (refs : TagRefs) (m : ℕ) :
    projAt (roleProj (ptAt Φ σL Pt z) (ptAt Φ σL Pg z) kr) (refIdxTag refs m) =
      projAt (roleProj (ptAt Φ σL Pt (cfgList (refConfig (z, z) refs)))
        (ptAt Φ σL Pg (cfgList (refConfig (z, z) refs))) kr) (refIdxTag refs₀ m) := by
  cases kr <;> first
    | exact projAt_ptAt_refIdxTag Φ σL Pt z refs m
    | exact projAt_ptAt_refIdxTag Φ σL Pg z refs m

/-- The input projection of a guarded coupon at the standard references. -/
theorem inProj_canon (c : Fin T.signature.coupons) (z : List (Fin d)) (refs : TagRefs) :
    inProj roleOf Φ σL (ptAt Φ σL Pt z) (ptAt Φ σL Pg z) (Fin.castAdd T.letters c, refs) =
      inProj roleOf Φ σL (ptAt Φ σL Pt (cfgList (refConfig (z, z) refs)))
        (ptAt Φ σL Pg (cfgList (refConfig (z, z) refs))) (Fin.castAdd T.letters c, refs₀) := by
  simp only [inProj, Fin.addCases_left]
  split_ifs
  · exact portProj_congr₂ Φ σL _ _ _ fun m => projAt_roleProj_refIdxTag Φ σL Pt Pg _ z refs m
  · exact portProj_congr₂ Φ σL _ _ _ fun m => projAt_ptAt_refIdxTag Φ σL Pg z refs m
  · rfl

/-- The output projection of a guarded coupon at the standard references. -/
theorem outProj_canon (c : Fin T.signature.coupons) (z : List (Fin d)) (refs : TagRefs) :
    outProj ρ roleOf Φ σL (ptAt Φ σL Pt z) (ptAt Φ σL Pg z) (Fin.castAdd T.letters c, refs) =
      outProj ρ roleOf Φ σL (ptAt Φ σL Pt (cfgList (refConfig (z, z) refs)))
        (ptAt Φ σL Pg (cfgList (refConfig (z, z) refs))) (Fin.castAdd T.letters c, refs₀) := by
  simp only [outProj, Fin.addCases_left]
  split_ifs
  · exact portProj_congr₂ Φ σL _ _ _ fun m => projAt_roleProj_refIdxTag Φ σL Pt Pg _ z refs _
  · rfl

variable (Fam : List (Fin d) → ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
    Matrix (Φ.Idx (ofList σL ((withReaders T.signature).output a.1)) b c)
      (Φ.Idx (ofList σL ((withReaders T.signature).input a.1)) b c) ℂ)

/-- **The configured family of a coupon reads the tags only through its configuration** when the families of the
coupons read no tags (`hFc`): it is the configured family at the canonical tuple of its configuration. -/
theorem cfgFamily_canon
    (hFc : ∀ (z z' : List (Fin d)) (c : Fin T.signature.coupons) (r r' : TagRefs),
      Fam z (Fin.castAdd T.letters c, r) = Fam z' (Fin.castAdd T.letters c, r'))
    (c : Fin T.signature.coupons) (z : List (Fin d)) (refs : TagRefs) :
    cfgFamily ρ roleOf Φ σL (ptAt Φ σL Pt z) (ptAt Φ σL Pg z) (Fam z) (Fin.castAdd T.letters c, refs) =
      cfgFamily ρ roleOf Φ σL (ptAt Φ σL Pt (cfgList (refConfig (z, z) refs)))
        (ptAt Φ σL Pg (cfgList (refConfig (z, z) refs))) (Fam (cfgList (refConfig (z, z) refs)))
        (Fin.castAdd T.letters c, refs₀) := by
  funext b c'
  simp only [cfgFamily, projFamily]
  rw [inProj_canon roleOf Φ σL Pt Pg c z refs, outProj_canon ρ roleOf Φ σL Pt Pg c z refs,
    hFc z (cfgList (refConfig (z, z) refs)) c refs refs₀]

variable (hdiag : ∀ x v s s', Pt x v s s' ≠ 0 → s = s') (hdiagG : ∀ x v s s', Pg x v s s' ≠ 0 → s = s')

include hdiag hdiagG

omit hdiag hdiagG in
/-- **A nonzero entry of a configured family in Kronecker coordinates** has its output in the row support and its
input in the column support of the projectors of the readers, and fitting label paths between the outer labels. -/
theorem cfgFamily_ports (z : List (Fin d)) (a : RefAtom (withReaders T.signature)) (b c : J₀)
    (o : WordIdx (pdim Φ σL) ((withReaders T.signature).output a.1))
    (i : WordIdx (pdim Φ σL) ((withReaders T.signature).input a.1))
    (h : (kronAt Φ σL ((withReaders T.signature).output a.1) b c *
      cfgFamily ρ roleOf Φ σL (ptAt Φ σL Pt z) (ptAt Φ σL Pg z) (Fam z) a b c *
        (kronAt Φ σL ((withReaders T.signature).input a.1) b c)ᴴ) o i ≠ 0) :
    (∃ q : Path J₀ ((withReaders T.signature).output a.1), q 0 = b ∧ q (Fin.last _) = c ∧ LabelsFit Φ σL _ q o) ∧
    (∃ p : Path J₀ ((withReaders T.signature).input a.1), p 0 = b ∧ p (Fin.last _) = c ∧ LabelsFit Φ σL _ p i) ∧
    InSupp (posOp ((withReaders T.signature).output a.1)
      (outProj ρ roleOf Φ σL (ptAt Φ σL Pt z) (ptAt Φ σL Pg z) a)) o ∧
    InSupp (posOp ((withReaders T.signature).input a.1)
      (inProj roleOf Φ σL (ptAt Φ σL Pt z) (ptAt Φ σL Pg z) a)) i := by
  obtain ⟨⟨ξ, hξ⟩, ⟨η, hη⟩⟩ := exists_ne_of_mul_conj_ne h
  refine ⟨exists_fit_of_kronAt_ne Φ σL _ b c o ξ hξ, exists_fit_of_kronAt_ne Φ σL _ b c i η hη, ?_, ?_⟩
  · have e : kronAt Φ σL ((withReaders T.signature).output a.1) b c *
        cfgFamily ρ roleOf Φ σL (ptAt Φ σL Pt z) (ptAt Φ σL Pg z) (Fam z) a b c *
          (kronAt Φ σL ((withReaders T.signature).input a.1) b c)ᴴ =
        (kronAt Φ σL ((withReaders T.signature).output a.1) b c *
          (kronAt Φ σL ((withReaders T.signature).output a.1) b c)ᴴ) *
        (posOp ((withReaders T.signature).output a.1) (outProj ρ roleOf Φ σL (ptAt Φ σL Pt z) (ptAt Φ σL Pg z) a) *
          (kronAt Φ σL ((withReaders T.signature).output a.1) b c * Fam z a b c *
            (kronAt Φ σL ((withReaders T.signature).input a.1) b c)ᴴ *
            posOp ((withReaders T.signature).input a.1) (inProj roleOf Φ σL (ptAt Φ σL Pt z) (ptAt Φ σL Pg z) a) *
            (kronAt Φ σL ((withReaders T.signature).input a.1) b c *
              (kronAt Φ σL ((withReaders T.signature).input a.1) b c)ᴴ))) := by
      simp only [cfgFamily, projFamily, Matrix.mul_assoc]
    rw [e, kronAt_mul_conjTranspose, Matrix.diagonal_mul, Matrix.mul_apply] at h
    obtain ⟨o', -, ho'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
    exact ⟨o', Or.inl (left_ne_zero_of_mul ho')⟩
  · have e : kronAt Φ σL ((withReaders T.signature).output a.1) b c *
        cfgFamily ρ roleOf Φ σL (ptAt Φ σL Pt z) (ptAt Φ σL Pg z) (Fam z) a b c *
          (kronAt Φ σL ((withReaders T.signature).input a.1) b c)ᴴ =
        (kronAt Φ σL ((withReaders T.signature).output a.1) b c *
          (kronAt Φ σL ((withReaders T.signature).output a.1) b c)ᴴ *
          posOp ((withReaders T.signature).output a.1) (outProj ρ roleOf Φ σL (ptAt Φ σL Pt z) (ptAt Φ σL Pg z) a) *
          kronAt Φ σL ((withReaders T.signature).output a.1) b c * Fam z a b c *
          (kronAt Φ σL ((withReaders T.signature).input a.1) b c)ᴴ *
          posOp ((withReaders T.signature).input a.1) (inProj roleOf Φ σL (ptAt Φ σL Pt z) (ptAt Φ σL Pg z) a)) *
        (kronAt Φ σL ((withReaders T.signature).input a.1) b c *
          (kronAt Φ σL ((withReaders T.signature).input a.1) b c)ᴴ) := by
      simp only [cfgFamily, projFamily, Matrix.mul_assoc]
    rw [e, kronAt_mul_conjTranspose Φ σL ((withReaders T.signature).input a.1), Matrix.mul_diagonal,
      Matrix.mul_apply] at h
    obtain ⟨i', -, hi'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul h)
    exact ⟨i', Or.inr (right_ne_zero_of_mul hi')⟩

end Proj

/-! ## The blocks of the guarded roles -/

section Blocks

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ}
  (σ' : Fin T.letters → ι) {e : Fin d ≃ Fin Dp}
  (Pt Pg : ∀ x : Fin T.letters, Fin d → Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ)
  (Fam : List (Fin d) → ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)

/-- **The end label of the input of a role** at a configuration from the label of its left face: the end of the steps
its law prescribes on its input. -/
def endOf (k : CompiledRole N W) (τ : Config d) (l : J₀) : J₀ :=
  stepEnd (roleCs lineR (tagSteps tagTr) ρ.words k τ).1 l

/-- **The block of a guarded role** at a configuration and the label of its left face: its family between the
projectors of the readers at the tags of the configuration, in Kronecker coordinates between the label and the end of
its input. -/
def guardBlk (k : CompiledRole N W) (τ : Config d) (l : J₀) :
    AtomBlock Φ σ' (Fin.castAdd T.letters (ρ.coupon k)) :=
  kronAt Φ (someL σ') ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))) l
      (endOf ρ tagTr lineR k τ l) *
    cfgFamily ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ)) (ptAt Φ (someL σ') Pg (cfgList τ))
      (Fam (cfgList τ))
      (Fin.castAdd T.letters (ρ.coupon k), refs₀) l (endOf ρ tagTr lineR k τ l) *
    (kronAt Φ (someL σ') ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))) l
      (endOf ρ tagTr lineR k τ l))ᴴ

omit [DecidableEq J₀] in
/-- The law of an atom gives an admissible output path. -/
theorem adm_of_fibreLaw (zz : List (Fin d) × List (Fin d)) (a : RefAtom (withReaders T.signature))
    (p : Path J₀ ((withReaders T.signature).input a.1)) (q : Path J₀ ((withReaders T.signature).output a.1))
    (h : fibreLaw lineR (tagSteps tagTr) ρ roleOf zz a p = some q) :
    Adm lineR (tagSteps tagTr) ρ roleOf zz a p q := by
  classical
  unfold fibreLaw at h
  split_ifs at h with he
  obtain rfl := Option.some.inj h
  exact he.choose_spec

omit [NeZero d] [Fintype J₀] [DecidableEq J₀] in
/-- A guarded role prescribes every step of its input. -/
theorem roleCs_in_isSome (k : CompiledRole N W) (hk : isGuardedRole k = true) (τ : Config d) :
    ∀ c ∈ (roleCs lineR (tagSteps tagTr) ρ.words k τ).1, c.isSome := by
  cases k <;> simp [isGuardedRole] at hk <;>
    simp [roleCs, roleTags, isGuardedRole, wordCs, CompiledRole.input]

omit [NeZero d] [Fintype J₀] [DecidableEq J₀] in
/-- The input configuration steps of a role have one entry per input letter. -/
theorem roleCs_in_length (k : CompiledRole N W) (τ : Config d) :
    (roleCs lineR (tagSteps tagTr) ρ.words k τ).1.length =
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))).length := by
  rw [coupon_in_eq ρ k, List.length_map]
  exact wordCs_length lineR _ _

omit [Fintype J₀] [DecidableEq J₀] in
/-- The output configuration steps of a role have one entry per output letter. -/
theorem roleCs_out_length' (k : CompiledRole N W) (τ : Config d) :
    (roleCs lineR (tagSteps tagTr) ρ.words k τ).2.length =
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))).length := by
  rw [coupon_out_eq ρ k, List.length_map]
  exact roleCs_out_length lineR (tagSteps tagTr) ρ k τ

/-- **Where the law holds the input of a guarded role ends at the end of its steps.** -/
theorem last_eq_endOf (hinj : ∀ k, roleOf (ρ.coupon k) = k) (k : CompiledRole N W) (hk : isGuardedRole k = true)
    (zz : List (Fin d) × List (Fin d)) (refs : TagRefs)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (h : fibreLaw lineR (tagSteps tagTr) ρ roleOf zz (Fin.castAdd T.letters (ρ.coupon k), refs) p = some q) :
    p (Fin.last _) = endOf ρ tagTr lineR k (refConfig zz refs) (p 0) := by
  have hA := adm_of_fibreLaw ρ roleOf tagTr lineR zz (Fin.castAdd T.letters (ρ.coupon k), refs) p q h
  have hs := hA.2.2.1
  rw [atomCs_coupon, hinj] at hs
  have e := stepsOK_end _ (lab p) (roleCs_in_isSome ρ tagTr lineR k hk _) hs
  rw [roleCs_in_length ρ tagTr lineR k, lab_last, lab_zero] at e
  exact e

variable {S : Set (RefAtom (withReaders T.signature))} {kt : ℕ}
  {legs : RefAtom (withReaders T.signature) → ℕ} {idx : ∀ a, Fin (legs a) → ℕ}
  {Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ}

/-- **Where the law holds the fibre block of a guarded role at the tags is its block** at the configuration of the
tags and the label of its left face, when its family at the points of the tags is the configured family (`hΨ`) and
the families of the coupons read no tags (`hFc`). -/
theorem guard_blk (hinj : ∀ k, roleOf (ρ.coupon k) = k) (k : CompiledRole N W) (hk : isGuardedRole k = true)
    (hΨ : ∀ (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature)), a ∈ S →
      Ψ a (tagPointAt ι e t (idx a)) =
        cfgFamily ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (List.ofFn t)) (ptAt Φ (someL σ') Pg (List.ofFn t))
          (Fam (List.ofFn t)) a)
    (hFc : ∀ (z z' : List (Fin d)) (c : Fin T.signature.coupons) (r r' : TagRefs),
      Fam z (Fin.castAdd T.letters c, r) = Fam z' (Fin.castAdd T.letters c, r'))
    (refs : TagRefs) (h : (Fin.castAdd T.letters (ρ.coupon k), refs) ∈ S) (t : Fin kt → Fin d)
    (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
    (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
    (hlaw : fibreLaw lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t)
      (Fin.castAdd T.letters (ρ.coupon k), refs) p = some q) :
    tagBlock (e := e) legs idx Ψ (Fin.castAdd T.letters (ρ.coupon k), refs) t p =
      guardBlk ρ roleOf tagTr lineR Φ σ' Pt Pg Fam k (refConfig (List.ofFn t, List.ofFn t) refs) (p 0) := by
  have hend := last_eq_endOf ρ roleOf tagTr lineR hinj k hk _ refs p q hlaw
  unfold tagBlock guardBlk
  rw [hΨ t _ h, cfgFamily_canon ρ roleOf Φ (someL σ') Pt Pg Fam hFc, hend]

end Blocks

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
