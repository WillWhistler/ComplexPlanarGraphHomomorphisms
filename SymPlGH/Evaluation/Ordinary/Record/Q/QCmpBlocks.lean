module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCmpReads
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QTablesLive
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCupSupport

@[expose] public section

attribute [local simp] Function.swap

/-!
# The blocks and local matrices of the codes of a comparison of a type Q record

Labels are propagated through the planar dual graph, at the blocks of type Q, and compared (Lemmas 17.26 and 17.27).

The blocks of the codes at two tuples (`qBlkU`): a coded coupon has the block of its forgotten atom at the tuple its
tag references read, the cup of a letter its pure cup, and the reflected codes the conjugate transposed blocks. The
local matrices of the codes at an exterior label (`qMatU`): a coded coupon has its local matrix at the label path of
its label references, the cup of a letter its block at the label path of its label references, and the reflected
codes the conjugate transposed local matrices. When the blocks read the tags through the configuration of their
references, these are local data of the comparison (`qCmpLocal`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix
open scoped Matrix BigOperators Kronecker

/-! ## Transport of blocks along equalities of words -/

section Cast

variable {n : ℕ} {Λ : Type} {dim : Fin n → ℕ} {K : Type} [CommRing K]

/-- Blocks transported along equalities of the words. -/
def castBlkW {u u' v v' : List (Fin n)} (hu : u = u') (hv : v = v')
    (X : Path Λ u → Path Λ v → Matrix (WordIdx dim v) (WordIdx dim u) K) :
    Path Λ u' → Path Λ v' → Matrix (WordIdx dim v') (WordIdx dim u') K := by
  subst hu; subst hv; exact X

/-- A matrix transported along equalities of the words. -/
def castMatW {u u' v v' : List (Fin n)} (hu : u = u') (hv : v = v') (X : Matrix (WordIdx dim v) (WordIdx dim u) K) :
    Matrix (WordIdx dim v') (WordIdx dim u') K := by
  subst hu; subst hv; exact X

/-- Casting blocks along equal words is heterogeneously equal to the original. -/
theorem castBlkW_heq {u u' v v' : List (Fin n)} (hu : u = u') (hv : v = v')
    (X : Path Λ u → Path Λ v → Matrix (WordIdx dim v) (WordIdx dim u) K) : HEq (castBlkW hu hv X) X := by
  subst hu; subst hv; rfl

/-- Casting a matrix along equal words is heterogeneously equal to the original. -/
theorem castMatW_heq {u u' v v' : List (Fin n)} (hu : u = u') (hv : v = v')
    (X : Matrix (WordIdx dim v) (WordIdx dim u) K) : HEq (castMatW hu hv X) X := by
  subst hu; subst hv; rfl

variable [Fintype Λ] [DecidableEq Λ]

/-- The value of a cast atom is the cast matrix. -/
theorem value_castP_atom {A : Type} {inp out : A → List (Fin n)}
    (M : ∀ a, Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K) (a : A) {u v : List (Fin n)} (hu : inp a = u)
    (hv : out a = v) : PExpr.value dim M (castP hu hv (.atom a)) = castMatW hu hv (M a) := by
  subst hu; subst hv; rfl

/-- The block value of a cast atom is the cast block. -/
theorem lvalB_castP_atom {A : Type} {inp out : A → List (Fin n)}
    (blk : ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K) (a : A)
    {u v : List (Fin n)} (hu : inp a = u) (hv : out a = v) (q : Path Λ v) (j : WordIdx dim v) (p : Path Λ u)
    (i : WordIdx dim u) :
    lvalB blk (castP hu hv (.atom a)) (q, j) (p, i) =
      if q 0 = p 0 ∧ q (Fin.last _) = p (Fin.last _) then castBlkW hu hv (blk a) p q j i else 0 := by
  subst hu; subst hv; rfl

end Cast

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary CodeLegs SymPlGH.Complexity SymPlGH.Complexity.Structured

/-! ## Tags read through configurations -/

section Configs

variable {D nC : ℕ} [NeZero D]

/-- Selecting references does not change the configuration on a diagonal pair. -/
theorem refConfig_whichRefsL (t : List (Fin D)) (b : Bool) (rs : TagRefsL nC) :
    refConfig (t, t) (whichRefsL b rs).1 = refConfig (t, t) rs.1 := by
  cases b <;> simp [whichRefsL, refConfig, refTag]

end Configs

section Law

variable {Gl : Type} [_root_.Group Gl] {N : ℕ} {W : Type} {D : ℕ} [NeZero D] (tagTr : Fin D → Gl)
  {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L} (ρ : CompiledRoles T N W)
  (roleOf : Fin T.signature.coupons → CompiledRole N W) (zz : List (Fin D) × List (Fin D))
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction Gl J₀] (lineR : LineLetter N → Gl)

/-- **The law of an atom reads its tags through their configuration.** -/
theorem fibreLawP_congr (k : Fin (withReaders T.signature).coupons) (r r' : TagRefs)
    (h : refConfig zz r = refConfig zz r') :
    fibreLawP (J₀ := J₀) lineR tagTr ρ roleOf zz (k, r) = fibreLawP (J₀ := J₀) lineR tagTr ρ roleOf zz (k, r') := by
  have hA : AdmP (J₀ := J₀) lineR tagTr ρ roleOf zz (k, r) = AdmP (J₀ := J₀) lineR tagTr ρ roleOf zz (k, r') := by
    funext p q
    simp only [AdmP, atomCsP, h]
  unfold fibreLawP
  rw [hA]

end Law

/-! ## The blocks and the local matrices of the codes -/

section Blocks

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W)
  (roleOf : Fin Tb.signature.coupons → CompiledRole N W) [NeZero Tb.letters]
  {D : ℕ} [NeZero D] (tagTr : Fin D → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  {dQ : Fin Tb.letters → ℕ} {K : Type} [CommRing K] {kt : ℕ}
  (Bf : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx dQ ((withReaders Tb.signature).output a.1)) (WordIdx dQ ((withReaders Tb.signature).input a.1)) K)
  (hsupp : ∀ t a p q, q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p ≠ some q →
    Bf t a p q = 0)
  (σ : K →+* K)
  (cupQ : ∀ x : CompiledLetter N, J₀ → J₀ →
    Matrix (WordIdx dQ [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (WordIdx dQ ([] : List (Fin Tb.letters))) K)

/-- The words of a dual pair of letters. -/
theorem qDual_words (x : CompiledLetter N) (a' : Fin Tb.letters) (h : ρ.letter x = a') :
    [ρ.letter (CompiledLetter.dualL x), ρ.letter x] = [qDualLetter ρ a', a'] := by
  rw [← qDualLetter_letter ρ x, h]

open Classical in
/-- **The cup of a letter**: the cup of a compiled letter of it, at the outer label and the middle label. -/
def qCupBase (a' : Fin Tb.letters) : Path J₀ ([] : List (Fin Tb.letters)) → Path J₀ [qDualLetter ρ a', a'] →
    Matrix (WordIdx dQ [qDualLetter ρ a', a']) (WordIdx dQ ([] : List (Fin Tb.letters))) K :=
  if h : ∃ x, ρ.letter x = a' then
    castBlkW rfl (qDual_words ρ h.choose a' h.choose_spec) (fun (p : Path J₀ ([] : List (Fin Tb.letters)))
      (q : Path J₀ [ρ.letter (CompiledLetter.dualL h.choose), ρ.letter h.choose]) => cupQ h.choose (p 0) (q 1))
  else fun _ _ => 0

/-- The cup base of a letter, as a block on the dual pair. -/
theorem qCupBase_letter (x : CompiledLetter N) :
    HEq (qCupBase ρ cupQ (ρ.letter x)) (fun (p : Path J₀ ([] : List (Fin Tb.letters)))
      (q : Path J₀ [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) => cupQ x (p 0) (q 1)) := by
  have h : ∃ y, ρ.letter y = ρ.letter x := ⟨x, rfl⟩
  have hx : h.choose = x := ρ.letter_injective h.choose_spec
  unfold qCupBase
  rw [dite_eq_left h]
  refine (castBlkW_heq _ _ _).trans ?_
  have key : ∀ y, y = x → HEq (fun (p : Path J₀ ([] : List (Fin Tb.letters)))
      (q : Path J₀ [ρ.letter (CompiledLetter.dualL y), ρ.letter y]) => cupQ y (p 0) (q 1))
      (fun (p : Path J₀ ([] : List (Fin Tb.letters)))
      (q : Path J₀ [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) => cupQ x (p 0) (q 1)) := by
    rintro _ rfl; rfl
  exact key _ hx

/-- The input word of a coupon is the input of its code. -/
theorem qWords_coupon_inp (k : Fin (withReaders Tb.signature).coupons) :
    (withReaders Tb.signature).input k = (qCodeWords ρ (false, Fin.castAdd Tb.letters k)).1 := by
  rw [qCodeWords_coupon]; rfl

/-- The output word of a coupon is the output of its code. -/
theorem qWords_coupon_out (k : Fin (withReaders Tb.signature).coupons) :
    (withReaders Tb.signature).output k = (qCodeWords ρ (false, Fin.castAdd Tb.letters k)).2 := by
  rw [qCodeWords_coupon]; rfl

/-- The input word of a cup code is empty. -/
theorem qWords_cup_inp (a' : Fin Tb.letters) :
    ([] : List (Fin Tb.letters)) = (qCodeWords ρ (false, Fin.natAdd (withReaders Tb.signature).coupons a')).1 := by
  rw [qCodeWords_cup]; rfl

/-- The output word of a cup code is the dual pair of letters. -/
theorem qWords_cup_out (a' : Fin Tb.letters) :
    [qDualLetter ρ a', a'] = (qCodeWords ρ (false, Fin.natAdd (withReaders Tb.signature).coupons a')).2 := by
  rw [qCodeWords_cup]; rfl

/-- **The block of an unreflected code** at two tuples: the block of the forgotten coupon at the tuple its tag
references read, or the cup of the letter. -/
def qBase (a b : Fin kt → Fin D) (i : Fin ((withReaders Tb.signature).coupons + Tb.letters))
    (rs : TagRefsL (1 + 2 * N)) :
    Path J₀ (qCodeWords ρ (false, i)).1 → Path J₀ (qCodeWords ρ (false, i)).2 →
      Matrix (WordIdx dQ (qCodeWords ρ (false, i)).2) (WordIdx dQ (qCodeWords ρ (false, i)).1) K :=
  Fin.addCases (motive := fun i => Path J₀ (qCodeWords ρ (false, i)).1 → Path J₀ (qCodeWords ρ (false, i)).2 →
      Matrix (WordIdx dQ (qCodeWords ρ (false, i)).2) (WordIdx dQ (qCodeWords ρ (false, i)).1) K)
    (fun k => castBlkW (qWords_coupon_inp ρ k) (qWords_coupon_out ρ k) (Bf (cond rs.1.1.1 b a) (k, rs.1)))
    (fun a' => castBlkW (qWords_cup_inp ρ a') (qWords_cup_out ρ a') (qCupBase ρ cupQ a')) i

/-- **The blocks of the codes at two tuples**: the reflected codes have the conjugate transposed blocks. -/
def qBlkU (a b : Fin kt → Fin D) : ∀ o : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N),
    Path J₀ (qInpQ ρ o) → Path J₀ (qOutQ ρ o) → Matrix (WordIdx dQ (qOutQ ρ o)) (WordIdx dQ (qInpQ ρ o)) K
  | (false, i, rs) => qBase ρ Bf cupQ a b i rs
  | (true, i, rs) => fun q p => (qBase ρ Bf cupQ a b i rs p q)ᵀ.map σ

/-- **The local matrix of an unreflected code** at an exterior label and two tuples: a coded coupon has its local
matrix at the label path of its label references, the cup of a letter its block there. -/
def qLocBase (a b : Fin kt → Fin D) (x : J₀) (i : Fin ((withReaders Tb.signature).coupons + Tb.letters))
    (rs : TagRefsL (1 + 2 * N)) :
    Matrix (WordIdx dQ (qCodeWords ρ (false, i)).2) (WordIdx dQ (qCodeWords ρ (false, i)).1) K :=
  Fin.addCases
    (motive := fun i => Matrix (WordIdx dQ (qCodeWords ρ (false, i)).2) (WordIdx dQ (qCodeWords ρ (false, i)).1) K)
    (fun k => castMatW (qWords_coupon_inp ρ k) (qWords_coupon_out ρ k)
      (locAtPath (qFibreTablesL ρ roleOf tagTr lineR (List.ofFn (cond rs.1.1.1 b a), List.ofFn (cond rs.1.1.1 b a))
        (Bf (cond rs.1.1.1 b a)) (hsupp (cond rs.1.1.1 b a))) (k, rs)
        (wiresPath (tagSteps tagTr) (codeTrOf lineR) (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x
          (rs.2.1.map (refLab (List.ofFn a, List.ofFn b)))) (rs.2.2.map (refLab (List.ofFn a, List.ofFn b))))))
    (fun a' => castMatW (qWords_cup_inp ρ a') (qWords_cup_out ρ a') (qCupBase ρ cupQ a'
      (atLabel (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x (rs.2.1.map (refLab (List.ofFn a, List.ofFn b)))))
      (wiresPath (tagSteps tagTr) (codeTrOf lineR) (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x
        (rs.2.1.map (refLab (List.ofFn a, List.ofFn b)))) (rs.2.2.map (refLab (List.ofFn a, List.ofFn b)))))) i

/-- **The local matrices of the codes at an exterior label and two tuples**: the reflected codes have the conjugate
transposed local matrices. -/
def qMatU (a b : Fin kt → Fin D) (x : J₀) : ∀ o : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N),
    Matrix (WordIdx dQ (qOutQ ρ o)) (WordIdx dQ (qInpQ ρ o)) K
  | (false, i, rs) => qLocBase ρ roleOf tagTr lineR Bf hsupp cupQ a b x i rs
  | (true, i, rs) => (qLocBase ρ roleOf tagTr lineR Bf hsupp cupQ a b x i rs)ᵀ.map σ

/-- Casting blocks along wire paths. -/
theorem castBlkW_wires {Gl : Type} [_root_.Group Gl] [MulAction Gl J₀] {D' nC' : ℕ} [NeZero D'] (tS : Fin D' → Gl)
    (cS : Fin nC' → Gl) {u u' v v' : List (Fin Tb.letters)} (hu : u = u') (hv : v = v')
    (X : Path J₀ u → Path J₀ v → Matrix (WordIdx dQ v) (WordIdx dQ u) K) (y : J₀) (ws ws' : List (LabVal D' nC')) :
    castBlkW hu hv X (wiresPath tS cS y ws (w := u')) (wiresPath tS cS y ws' (w := v')) =
      castMatW hu hv (X (wiresPath tS cS y ws) (wiresPath tS cS y ws')) := by
  subst hu; subst hv; rfl

/-- The local matrix of the cup of a letter is its block at the label path of its label references. -/
theorem qLocBase_cup (a b : Fin kt → Fin D) (x : J₀) (a' : Fin Tb.letters) (rs : TagRefsL (1 + 2 * N)) :
    qLocBase ρ roleOf tagTr lineR Bf hsupp cupQ a b x (Fin.natAdd _ a') rs =
      qBase ρ Bf cupQ a b (Fin.natAdd _ a') rs
        (wiresPath (tagSteps tagTr) (codeTrOf lineR) (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x
          (rs.2.1.map (refLab (List.ofFn a, List.ofFn b)))) ([] : List (LabVal D (1 + 2 * N))))
        (wiresPath (tagSteps tagTr) (codeTrOf lineR) (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x
          (rs.2.1.map (refLab (List.ofFn a, List.ofFn b)))) (rs.2.2.map (refLab (List.ofFn a, List.ofFn b)))) := by
  unfold qLocBase qBase
  rw [Fin.addCases_right, Fin.addCases_right, castBlkW_wires, atLabel_eq_wiresPath (tagSteps tagTr) (codeTrOf lineR) _
    ([] : List (LabVal D (1 + 2 * N)))]

variable (hBflag : ∀ t k (r r' : TagRefs),
    refConfig (List.ofFn t, List.ofFn t) r = refConfig (List.ofFn t, List.ofFn t) r' →
    Bf t (k, r) = Bf t (k, r'))

include hBflag in
/-- The local matrix at a path depends only on the fibre of the references. -/
theorem locAtPath_fibre_congr (t : Fin kt → Fin D) (k : Fin (withReaders Tb.signature).coupons)
    (rs rs' : TagRefsL (1 + 2 * N))
    (h : refConfig (List.ofFn t, List.ofFn t) rs.1 = refConfig (List.ofFn t, List.ofFn t) rs'.1)
    (p : Path J₀ ((withReaders Tb.signature).input k)) :
    locAtPath (qFibreTablesL ρ roleOf tagTr lineR (List.ofFn t, List.ofFn t) (Bf t) (hsupp t)) (k, rs) p =
      locAtPath (qFibreTablesL ρ roleOf tagTr lineR (List.ofFn t, List.ofFn t) (Bf t) (hsupp t)) (k, rs') p := by
  have hl : (qFibreTablesL ρ roleOf tagTr lineR (List.ofFn t, List.ofFn t) (Bf t) (hsupp t)).law (k, rs) p =
      (qFibreTablesL ρ roleOf tagTr lineR (List.ofFn t, List.ofFn t) (Bf t) (hsupp t)).law (k, rs') p :=
    congrFun (fibreLawP_congr (tagSteps tagTr) ρ roleOf _ lineR k rs.1 rs'.1 h) p
  have hb : ∀ q, (qFibreTablesL ρ roleOf tagTr lineR (List.ofFn t, List.ofFn t) (Bf t) (hsupp t)).blk (k, rs) p q =
      (qFibreTablesL ρ roleOf tagTr lineR (List.ofFn t, List.ofFn t) (Bf t) (hsupp t)).blk (k, rs') p q := fun q =>
    by
      show (if q 0 = p 0 ∧ q (Fin.last _) = p (Fin.last _) then Bf t (k, rs.1) p q else 0) =
        if q 0 = p 0 ∧ q (Fin.last _) = p (Fin.last _) then Bf t (k, rs'.1) p q else 0
      rw [hBflag t k rs.1 rs'.1 h]
  unfold locAtPath
  rw [hl]
  cases (qFibreTablesL ρ roleOf tagTr lineR (List.ofFn t, List.ofFn t) (Bf t) (hsupp t)).law (k, rs') p with
  | none => rfl
  | some q => exact hb q

/-- Resolving references selected `false` is resolving at the first configuration. -/
theorem map_refLab_which_false (a b : Fin kt → Fin D) (S : List (LabRef (1 + 2 * N))) :
    (S.map (whichLabRef false)).map (refLab (List.ofFn a, List.ofFn b)) = S.map (refLab (List.ofFn a, List.ofFn a)) :=
  map_refLab_which _ false S

/-- Resolving references selected `true` is resolving at the second configuration. -/
theorem map_refLab_which_true (a b : Fin kt → Fin D) (S : List (LabRef (1 + 2 * N))) :
    (S.map (whichLabRef true)).map (refLab (List.ofFn a, List.ofFn b)) = S.map (refLab (List.ofFn b, List.ofFn b)) :=
  map_refLab_which _ true S

include hBflag in
/-- **The blocks and local matrices of the codes are local data of the comparison**, when the blocks read the tags
through the configuration of their references. -/
theorem qCmpLocal_of (hσ : ∀ z, σ (σ z) = z) (a b : Fin kt → Fin D) :
    QCmpLocal ρ roleOf tagTr lineR Bf hsupp (qBlkU ρ Bf σ cupQ a b) σ a b
      (qMatU ρ roleOf tagTr lineR Bf hsupp σ cupQ a b) where
  swapB o := by
    obtain ⟨_ | _, i, rs⟩ := o
    · exact HEq.rfl
    · show HEq (qBase ρ Bf cupQ a b i rs) (fun q p => ((qBase ρ Bf cupQ a b i rs q p)ᵀ.map σ)ᵀ.map σ)
      refine heq_of_eq (funext fun p => funext fun q => ?_)
      ext j k
      simp [hσ]
  swapM x o := by
    obtain ⟨_ | _, i, rs⟩ := o
    · exact HEq.rfl
    · show HEq (qLocBase ρ roleOf tagTr lineR Bf hsupp cupQ a b x i rs)
        (((qLocBase ρ roleOf tagTr lineR Bf hsupp cupQ a b x i rs)ᵀ.map σ)ᵀ.map σ)
      refine heq_of_eq ?_
      ext j k
      simp [hσ]
  copyB0 c := by
    show HEq (qBase ρ Bf cupQ a b (Fin.castAdd _ c.1) (whichRefsL false c.2)) (Bf a (c.1, c.2.1))
    unfold qBase
    rw [Fin.addCases_left]
    exact (castBlkW_heq _ _ _).trans (heq_of_eq (hBflag a c.1 _ _ (refConfig_whichRefsL _ false c.2)))
  copyBT ctx c := by
    show HEq (qBase ρ Bf cupQ a b (Fin.castAdd _ c.1) ((whichRefsL true c.2).1, ctx ++ (whichRefsL true c.2).2.1,
      (whichRefsL true c.2).2.2)) (Bf b (c.1, c.2.1))
    unfold qBase
    rw [Fin.addCases_left]
    exact (castBlkW_heq _ _ _).trans (heq_of_eq (hBflag b c.1 _ _ (refConfig_whichRefsL _ true c.2)))
  copyM0 x c := by
    show HEq (qLocBase ρ roleOf tagTr lineR Bf hsupp cupQ a b x (Fin.castAdd _ c.1) (whichRefsL false c.2)) _
    unfold qLocBase
    rw [Fin.addCases_left]
    refine (castMatW_heq _ _ _).trans (heq_of_eq ?_)
    show locAtPath _ (c.1, whichRefsL false c.2) (wiresPath (tagSteps tagTr) (codeTrOf lineR)
      (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x ((c.2.2.1.map (whichLabRef false)).map
        (refLab (List.ofFn a, List.ofFn b)))) ((c.2.2.2.map (whichLabRef false)).map
          (refLab (List.ofFn a, List.ofFn b)))) = _
    rw [map_refLab_which_false, map_refLab_which_false]
    exact locAtPath_fibre_congr ρ roleOf tagTr lineR Bf hsupp hBflag a c.1 _ c.2 (refConfig_whichRefsL _ false c.2) _
  copyMT x ctx c := by
    show HEq (qLocBase ρ roleOf tagTr lineR Bf hsupp cupQ a b x (Fin.castAdd _ c.1)
      ((whichRefsL true c.2).1, ctx ++ (whichRefsL true c.2).2.1, (whichRefsL true c.2).2.2)) _
    unfold qLocBase
    rw [Fin.addCases_left]
    refine (castMatW_heq _ _ _).trans (heq_of_eq ?_)
    show locAtPath _ (c.1, ((whichRefsL true c.2).1, ctx ++ (whichRefsL true c.2).2.1, (whichRefsL true c.2).2.2))
      (wiresPath (tagSteps tagTr) (codeTrOf lineR)
      (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x ((ctx ++ c.2.2.1.map (whichLabRef true)).map
        (refLab (List.ofFn a, List.ofFn b)))) ((c.2.2.2.map (whichLabRef true)).map
          (refLab (List.ofFn a, List.ofFn b)))) = _
    rw [List.map_append, wiresLabel_append, map_refLab_which_true, map_refLab_which_true]
    exact locAtPath_fibre_congr ρ roleOf tagTr lineR Bf hsupp hBflag b c.1
      ((whichRefsL true c.2).1, ctx ++ (whichRefsL true c.2).2.1, (whichRefsL true c.2).2.2) c.2
      (refConfig_whichRefsL _ true c.2) _
  cup x ctx rest xi := by
    rw [value_castP_atom]
    funext j k
    rw [lvalB_castP_atom, ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, wiresLabel_rev_step _ _ _ _⟩),
      atLabel_eq_wiresPath (tagSteps tagTr) (codeTrOf lineR) _ ([] : List (LabVal D (1 + 2 * N))), castBlkW_wires]
    show castMatW _ _ (qLocBase ρ roleOf tagTr lineR Bf hsupp cupQ a b x (Fin.natAdd _ (ρ.letter xi.1)) _) j k = _
    rw [qLocBase_cup]
    rfl
  cap x ctx rest xi := by
    rw [value_castP_atom]
    funext j k
    rw [lvalB_castP_atom, ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, (wiresLabel_rev_step _ _ _ _).symm⟩),
      atLabel_eq_wiresPath (tagSteps tagTr) (codeTrOf lineR) _ ([] : List (LabVal D (1 + 2 * N))), castBlkW_wires]
    show castMatW _ _ ((qLocBase ρ roleOf tagTr lineR Bf hsupp cupQ a b x (Fin.natAdd _ (ρ.letter xi.1)) _)ᵀ.map σ)
      j k = _
    rw [qLocBase_cup]
    rfl

end Blocks

end Ribbon

/-! ## The pure cups of type Q on the embedded coordinates -/

section PureCups

variable {n : ℕ} {Λ : Type} {dA dB : Fin n → ℕ} {K : Type} [CommRing K] (emb : ∀ x, Fin (dA x) → Fin (dB x))

/-- **Blocks supported on the embedded coordinates are the padded restricted blocks.** -/
theorem padX_restrict (hemb : ∀ x, Function.Injective (emb x)) (v : List (Fin n))
    (Y : Path Λ ([] : List (Fin n)) → Path Λ v → Matrix (WordIdx dB v) (WordIdx dB ([] : List (Fin n))) K)
    (hY : ∀ p q y c, Y p q y c ≠ 0 → ∃ y₀, y = padWordEmb emb v y₀) :
    padX emb [] v (fun p q j₀ i₀ => Y p q (padWordEmb emb v j₀) (padWordEmb emb [] i₀)) = Y := by
  funext p q
  ext j i
  simp only [padX, padWordEmb, Fintype.sum_unique, ite_true, mul_one]
  by_cases hj : ∃ j₀, j = padWordEmb emb v j₀
  · obtain ⟨j₀, rfl⟩ := hj
    rw [Finset.sum_eq_single j₀ (fun j₁ _ h => by
      rw [ite_eq_right_of_eq_false _ _ (eq_false fun e => h (padWordEmb_injective emb hemb v e).symm), zero_mul])
      (fun h => absurd (Finset.mem_univ _) h), ite_eq_left_of_eq_true _ _ (eq_true rfl), one_mul]
  · have h0 : Y p q j i = 0 := by
      by_contra h
      exact hj (hY p q j i h)
    rw [h0]
    exact Finset.sum_eq_zero fun j₀ _ => by
      rw [ite_eq_right_of_eq_false _ _ (eq_false fun e => hj ⟨j₀, e⟩), zero_mul]

end PureCups

namespace Ribbon

open SymPlGH.Decision.Spaces Word CodeLegs SymPlGH.Evaluation.Ordinary

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

section QCups

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables L} (ρ : CompiledRoles T N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {σ' : Fin T.letters → ι}
  {sd : ℕ} [NeZero sd] {s : Fin T.letters → ℕ} (hsd : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y))
  {μ : Fin T.letters → ℕ} (hμ : ∀ x, μ x ≤ 2)
  {dQ : Fin T.letters → ℕ} (spS : ∀ x, Fin (dQ x) ≃ Fin (sd ^ s x) × Fin (μ x))
  {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ} (crd : G × Fin k ↪ Fin sd)
  (spQ : ∀ x (_ _ : J₀), G → (Fin (s x) → Fin (k * 2)) → Prop)
  (hspQ : ∀ x l l' g ιQ, spQ x l l' g ιQ → ∃ (ι : Fin (s x) → Fin k) (b : Fin (μ x)),
    ιQ = fun j => finProdFinEquiv (ι j, (⟨b.val, b.isLt.trans_le (hμ x)⟩ : Fin 2)))
  {K : Type} [CommRing K]

include hspQ in
/-- **The pure cups of type Q lie on the embedded coordinates** of the bits on every strand, for a support of tuples
with one bit on all strands. -/
theorem pureCupMatL_qSupp (x : CompiledLetter N) (l m : J₀)
    (y : WordIdx (strandDim (d := sd * 2) s) [ρ.letter (CompiledLetter.dualL x), ρ.letter x])
    (c : WordIdx (strandDim (d := sd * 2) s) ([] : List (Fin T.letters)))
    (h : pureCupMatL ρ s hsd spQ (qCrd crd) (K := K) x l m y c ≠ 0) :
    ∃ y₀, y = padWordEmb (qBitEmbK hμ spS) [ρ.letter (CompiledLetter.dualL x), ρ.letter x] y₀ := by
  obtain ⟨g, ιQ, ⟨hs₁, hs₂⟩, h2, h1⟩ := pureCupMat_ne_zero h
  obtain ⟨ι₁, b₁, rfl⟩ := hspQ _ _ _ _ _ hs₁
  obtain ⟨ι₂, b₂, he₂⟩ := hspQ _ _ _ _ _ hs₂
  rw [he₂, trCoord_qCrd crd _ (hμ _) g⁻¹ ι₂ b₂] at h1
  rw [trCoord_qCrd crd _ (hμ _) g ι₁ b₁] at h2
  refine ⟨((spS _).symm (trCoord crd g⁻¹ ι₂, b₂), ((spS _).symm (trCoord crd g ι₁, b₁), ())), ?_⟩
  obtain ⟨y1, y2, ⟨⟩⟩ := y
  simp only at h1 h2
  simp [padWordEmb, qBitEmbK, h1, h2]

/-- The pure cups of type Q restricted to the embedded coordinates. -/
def qPureCupR (x : CompiledLetter N) (l m : J₀) :
    Matrix (WordIdx dQ [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (WordIdx dQ ([] : List (Fin T.letters))) K :=
  fun j₀ i₀ => pureCupMatL ρ s hsd spQ (qCrd crd) (K := K) x l m
    (padWordEmb (qBitEmbK hμ spS) _ j₀) (padWordEmb (qBitEmbK hμ spS) _ i₀)

/-- **The partner of a strand coordinate of a letter on its dual**: the strands in the reverse order, each with the
inverse transition. -/
def relPartner (x : CompiledLetter N) (c : Fin (sd ^ s (ρ.letter x))) :
    Fin (sd ^ s (ρ.letter (CompiledLetter.dualL x))) :=
  finFunctionFinEquiv fun j => jinv crd (finFunctionFinEquiv.symm c (cupRevIdx ρ s hsd x j))

open Classical in
/-- **The relaxed cups of type Q** (Lemma 17.27, the dual basis on a reversed wire): every strand of the letter paired
with the inverse transition on the reversed strand of the dual letter, and the equal bits on the two legs. On the
coordinates of the tuples of the letter they are the pure cups; they are kernels of nested strand cups. -/
def qRelCup (x : CompiledLetter N) (_ _ : J₀) :
    Matrix (WordIdx dQ [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) (WordIdx dQ ([] : List (Fin T.letters))) K :=
  fun j _ => if (spS _ j.1).1 = relPartner ρ hsd crd x (spS _ j.2.1).1 ∧ (spS _ j.1).2.val = (spS _ j.2.1).2.val then 1
    else 0

end QCups

section PaddedCups

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} [NeZero N] {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W)
  [NeZero Tb.letters] {D : ℕ} [NeZero D]
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {σ' : Fin Tb.letters → ι}
  {sd : ℕ} [NeZero sd] {s : Fin Tb.letters → ℕ} (hsd : ∀ y, s (ρ.letter (CompiledLetter.dualL y)) = s (ρ.letter y))
  (hs : ∀ x, 0 < s x) {μ : Fin Tb.letters → ℕ} (hμ : ∀ x, μ x ≤ 2)
  {dQ : Fin Tb.letters → ℕ} (spS : ∀ x, Fin (dQ x) ≃ Fin (sd ^ s x) × Fin (μ x))
  {Gs : Type} [_root_.Group Gs] [DecidableEq Gs] {k : ℕ} (crd : Gs × Fin k ↪ Fin sd)
  (spQ : ∀ x (_ _ : J₀), Gs → (Fin (s x) → Fin (k * 2)) → Prop)
  (hspQ : ∀ x l l' g ιQ, spQ x l l' g ιQ → ∃ (ι : Fin (s x) → Fin k) (b : Fin (μ x)),
    ιQ = fun j => finProdFinEquiv (ι j, (⟨b.val, b.isLt.trans_le (hμ x)⟩ : Fin 2)))
  {K : Type} [CommRing K] {kt : ℕ}
  (Bf : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) →
    Matrix (WordIdx dQ ((withReaders Tb.signature).output a.1)) (WordIdx dQ ((withReaders Tb.signature).input a.1)) K)
  (σ : K →+* K)

end PaddedCups

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
