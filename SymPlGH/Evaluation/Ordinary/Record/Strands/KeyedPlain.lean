module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.KeyedUnion
public import SymPlGH.Evaluation.Ordinary.Record.Strands.KeyedChain
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LetterBlocksPlain

/-!
# The conditions of a plain role atom from letters read off by keys

See Lemma 17.27. A plain
role reads its tags only through the readers in front of its program and the marks of its lines; its letters do not
depend on the tags. Its strand matrix at a tag is a gate of the tag (the reader entries and the marks) times a sign of
square one times the value of its letters at positions, and its fibre block at the tag is the gate times one block,
the union of the blocks of the tags of one grade. When the letters are read off from that union by keys, the form of
the atom holds (`lformP_of_union_keys`), and a nonzero entry of its program has its output and input tuples in the
supports along the label paths of the law (`loutP_two_of_union_keys`, `lkillP_two_of_union_keys`). Every step of a
plain role is prescribed, so its block vanishes off the law when its nonzero entries step by the law
(`hlawP_of_steps`). A program of letters and crossings joins words of one length (`length_eq_of_kern_ne`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

/-! ## Programs of letters and crossings -/

section Widths

variable {K : Type} [Field K] {d : ℕ} [NeZero d] (par : Fin d → ZMod 2)

/-- **A move keeping the number of strands**: a letter or a crossing. -/
def KeepsWidth : Move K d → Prop
  | .mat _ _ => True
  | .cross _ => True
  | .cup _ _ => False
  | .cap _ _ => False

/-- A run of moves keeping the number of strands keeps a state supported at one length supported there. -/
theorem suppIn_run_length : ∀ (P : List (Move K d)), (∀ μ ∈ P, KeepsWidth μ) → ∀ (ψ : List (Fin d) → K) (L : ℕ),
    SuppIn ψ (fun w => w.length = L) → SuppIn (run par P ψ) (fun w => w.length = L)
  | [], _, _, _, h => h
  | μ :: P, hP, ψ, L, h => by
    have hμ : SuppIn (step par μ ψ) (fun w => w.length = L) := by
      have hk := hP μ List.mem_cons_self
      cases μ with
      | mat i A =>
        exact suppIn_mono (suppIn_mat par h i A) fun w hw => by
          obtain ⟨-, x, -, hx⟩ := hw
          rwa [List.length_set] at hx
      | cross i =>
        exact suppIn_mono (suppIn_cross par h i) fun w hw => by
          obtain ⟨-, hx⟩ := hw
          rwa [length_swapAt] at hx
      | cup i A => exact hk.elim
      | cap i A => exact hk.elim
    exact suppIn_run_length P (fun μ' h' => hP μ' (List.mem_cons_of_mem _ h')) _ L hμ

/-- **A nonzero kernel entry of a program of letters and crossings joins words of one length.** -/
theorem length_eq_of_kern_ne {P : List (Move K d)} (hP : ∀ μ ∈ P, KeepsWidth μ) {ys xs : List (Fin d)}
    (h : kern par P ys xs ≠ 0) : ys.length = xs.length :=
  suppIn_run_length par P hP (delta xs) xs.length
    (suppIn_mono (suppIn_delta xs) fun w hw => by rw [hw]) ys h

end Widths

/-! ## The form and the supports of a plain role atom -/

section Frames

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → G)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ}
  {σ' : Fin T.letters → ι} {κ : Lp.K →+* ℂ} {e : Fin d ≃ Fin Dp}
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2)

omit [Fintype G] in
/-- **The form of a plain atom from letters read off the union of its blocks by keys** (Lemma 17.27): when the
strand matrix of the atom at a tag and a label is a gate times a sign of square one times the value at positions of
letters `Ms` of the label and the grade of the tag (`hU`), the letters are read off by keys from the union `U` of the
blocks of the grade at the label multiplied entrywise by the sign (`hlet`), the fibre block of the atom at the tags is
the gate times the union where the law holds (`hblk`) and vanishes off the law (`hlaw`), the condition and the
positions determine the strand lists (`hdet`), the nonzero entries of the union satisfy the condition (`hpat`), every
letter but the carrier reads its output key off its input key (`hfun`), the input key at the carrier determines the
input keys among the nonzero entries (`hinU`) and among the strand lists the gate admits (`hin`), every entry is the
image of a field element (`hincl`), the nonzero entries fit the label paths of the law (`hfit`), and at equal labels
the grade and the index tuple of a coordinate of a total fibre determine it (`htotL`), the form of the atom holds in the
frames on index tuples. -/
theorem lformP_of_union_keys [NeZero n] (a : RefAtom (withReaders T.signature)) {kt : ℕ}
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hB : Fr.B = tupleB Φ (someL σ') (sOf ρ) tup)
    (htotL : ∀ x (t t' : Fin (pdim Φ (someL σ') x)), coordLabels Φ (someL σ') x t = coordLabels Φ (someL σ') x t' →
      grT Φ (someL σ') Fr.gr x t = grT Φ (someL σ') Fr.gr x t' →
      tupT Φ (someL σ') (sOf ρ) tup x t = tupT Φ (someL σ') (sOf ρ) tup x t' → t = t')
    (legs : RefAtom (withReaders T.signature) → ℕ) (idx : ∀ a, Fin (legs a) → ℕ)
    (Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
    {m : ℕ} (c : Fin m) (cond : J₀ → G → List (Fin sd) → List (Fin sd) → Prop)
    (pos : Fin m → List (Fin sd) → List (Fin sd) → Fin n × Fin n)
    (Ms : J₀ → G → Fin m → Matrix (Fin n) (Fin n) Lp.K) (gr : (Fin kt → Fin d) → G)
    (gate : (Fin kt → Fin d) → J₀ → List (Fin sd) → List (Fin sd) → Lp.K)
    (sg : List (Fin sd) → List (Fin sd) → Lp.K) (hsg : ∀ ys xs, sg ys xs * sg ys xs = 1)
    (hU : ∀ (t : Fin kt → Fin d) (l : J₀) (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output a.1))
      (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input a.1)),
      atomMatAtP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l a
          (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o) (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i) =
        gate t l (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
            (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)) *
          (sg (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
              (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)) *
            posVal (cond l (gr t)) pos (Ms l (gr t))
              (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
              (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))))
    (U : J₀ → G → Matrix (WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output a.1))
      (WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input a.1)) ℂ)
    (hlet : ∀ l g, Ms l g = keyLetters κ pos c
      (fun o i => κ (sg (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))) * U l g o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hdet : ∀ l g ys xs ys' xs', cond l g ys xs → cond l g ys' xs' → (∀ j, pos j ys xs = pos j ys' xs') →
      ys = ys' ∧ xs = xs')
    (hpat : ∀ l g o i, U l g o i ≠ 0 →
      cond l g (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hfun : ∀ l g o i o' i', U l g o i ≠ 0 → U l g o' i' ≠ 0 → ∀ j, j ≠ c →
      (pos j (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
          (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))).2 =
        (pos j (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o'))
          (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i'))).2 →
      (pos j (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
          (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))).1 =
        (pos j (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o'))
          (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i'))).1)
    (hinU : ∀ l g o i o' i', U l g o i ≠ 0 → U l g o' i' ≠ 0 →
      (pos c (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
          (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))).2 =
        (pos c (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o'))
          (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i'))).2 → ∀ j, j ≠ c →
      (pos j (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
          (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))).2 =
        (pos j (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o'))
          (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i'))).2)
    (hin : ∀ t l ys xs o i, gate t l ys xs ≠ 0 → U l (gr t) o i ≠ 0 →
      (pos c ys xs).2 = (pos c (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
          (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))).2 → ∀ j, j ≠ c →
      (pos j ys xs).2 = (pos j (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
          (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))).2)
    (hincl : ∀ l g o i, ∃ c', κ c' = U l g o i)
    (hblk : ∀ (t : Fin kt → Fin d) (p : Path J₀ ((withReaders T.signature).input a.1))
      (q : Path J₀ ((withReaders T.signature).output a.1)),
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p = some q →
      ∀ o i, LabelsFit Φ (someL σ') _ q o → LabelsFit Φ (someL σ') _ p i →
        tagBlock (e := e) legs idx Ψ a t p o i =
          κ (gate t (p 0) (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
            (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))) * U (p 0) (gr t) o i)
    (hfit : ∀ (t : Fin kt → Fin d) (p : Path J₀ ((withReaders T.signature).input a.1))
      (q : Path J₀ ((withReaders T.signature).output a.1)),
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p = some q →
      ∀ o i, U (p 0) (gr t) o i ≠ 0 → LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i)
    (hlaw : ∀ (t : Fin kt → Fin d) (p : Path J₀ ((withReaders T.signature).input a.1))
      (q : Path J₀ ((withReaders T.signature).output a.1)), EndsAgree p q →
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p ≠ some q →
      ∀ o i, LabelsFit Φ (someL σ') _ q o → LabelsFit Φ (someL σ') _ p i →
        tagBlock (e := e) legs idx Ψ a t p o i = 0) :
    LFormP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e) a (kt := kt) Fr legs idx
      Ψ := by
  have hinjS := toListS_tupCoords_injective_fit Φ (someL σ') crd (sOf ρ) Fr.gr tup Fr.pos htotL
  refine lformP_of_units ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par a Fr tup hB legs idx Ψ
    (fun t l ys xs => gate t l ys xs * (sg ys xs * posVal (cond l (gr t)) pos (Ms l (gr t)) ys xs)) hU hlaw
    fun t p q hl o i ho hi => ?_
  rw [hblk t p q hl o i ho hi, map_mul]
  by_cases hg : gate t (p 0) (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)) = 0
  · rw [hg, map_zero, zero_mul, zero_mul]
  · congr 1
    have hincl' : ∀ o i, ∃ c', κ c' = κ (sg (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))) * U (p 0) (gr t) o i := by
      intro o i
      obtain ⟨c₀, hc₀⟩ := hincl (p 0) (gr t) o i
      exact ⟨sg (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)) * c₀, by rw [map_mul, hc₀]⟩
    have hB' := block_eq_posVal_union κ (adm := fun ys xs => gate t (p 0) ys xs ≠ 0) (hdet _ _)
      (fun o i h => hpat _ _ o i (right_ne_zero_of_mul h))
      (fun o i o' i' h h' => hfun _ _ o i o' i' (right_ne_zero_of_mul h) (right_ne_zero_of_mul h'))
      (fun ys xs o i h h' => hin t (p 0) ys xs o i h (right_ne_zero_of_mul h'))
      (fun o i o' i' h h' => hinU _ _ o i o' i' (right_ne_zero_of_mul h) (right_ne_zero_of_mul h'))
      (fun o o' => hinjS _ q o o') (fun i i' => hinjS _ p i i')
      (fun o i h => hfit t p q hl o i (right_ne_zero_of_mul h)) hincl' o i ho hi hg
    rw [hlet, map_mul, ← hB', ← mul_assoc, ← map_mul, hsg, map_one, one_mul]

omit [Fintype G] in
/-- **The form of a plain atom from letters read off its keyed blocks** (Lemma 17.27): when the strand matrix of the
atom at a tag and a label is a gate times a sign of square one times the value at positions of letters `Ms` of the
label and the grade of the tag (`hU`), the letters are read off by keys from the union `U` of the blocks of the grade at
the label multiplied entrywise by the sign (`hlet`), the fibre block of the atom at the tags is the gate times the union
where the law holds (`hblk`) and vanishes off the law (`hlaw`), the condition and the positions determine the strand
lists (`hdet`), the nonzero entries of the union satisfy the condition (`hpat`) and are keyed at the carrier on the
strand lists the gate admits (`hkey`), every entry is the image of a field element (`hincl`), the nonzero entries fit
the label paths of the law (`hfit`), and at equal labels the grade and the index tuple of a coordinate of a total fibre
determine it (`htotL`), the form of the atom holds in the frames on index tuples. -/
theorem lformP_of_keys [NeZero n] (a : RefAtom (withReaders T.signature)) {kt : ℕ}
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hB : Fr.B = tupleB Φ (someL σ') (sOf ρ) tup)
    (htotL : ∀ x (t t' : Fin (pdim Φ (someL σ') x)), coordLabels Φ (someL σ') x t = coordLabels Φ (someL σ') x t' →
      grT Φ (someL σ') Fr.gr x t = grT Φ (someL σ') Fr.gr x t' →
      tupT Φ (someL σ') (sOf ρ) tup x t = tupT Φ (someL σ') (sOf ρ) tup x t' → t = t')
    (legs : RefAtom (withReaders T.signature) → ℕ) (idx : ∀ a, Fin (legs a) → ℕ)
    (Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
    {m : ℕ} (c : Fin m) (cond : J₀ → G → List (Fin sd) → List (Fin sd) → Prop)
    (pos : Fin m → List (Fin sd) → List (Fin sd) → Fin n × Fin n)
    (Ms : J₀ → G → Fin m → Matrix (Fin n) (Fin n) Lp.K) (gr : (Fin kt → Fin d) → G)
    (gate : (Fin kt → Fin d) → J₀ → List (Fin sd) → List (Fin sd) → Lp.K)
    (sg : List (Fin sd) → List (Fin sd) → Lp.K) (hsg : ∀ ys xs, sg ys xs * sg ys xs = 1)
    (hU : ∀ (t : Fin kt → Fin d) (l : J₀) (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output a.1))
      (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input a.1)),
      atomMatAtP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l a
          (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o) (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i) =
        gate t l (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
            (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)) *
          (sg (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
              (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)) *
            posVal (cond l (gr t)) pos (Ms l (gr t))
              (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
              (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))))
    (U : J₀ → G → Matrix (WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output a.1))
      (WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input a.1)) ℂ)
    (hlet : ∀ l g, Ms l g = keyLetters κ pos c
      (fun o i => κ (sg (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))) * U l g o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hdet : ∀ l g ys xs ys' xs', cond l g ys xs → cond l g ys' xs' → (∀ j, pos j ys xs = pos j ys' xs') →
      ys = ys' ∧ xs = xs')
    (hpat : ∀ l g o i, U l g o i ≠ 0 →
      cond l g (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hkey : ∀ t l, KeyedOn (· = c) pos
      (fun o i => κ (sg (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))) * U l (gr t) o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))
      (fun ys xs => gate t l ys xs ≠ 0))
    (hincl : ∀ l g o i, ∃ c', κ c' = U l g o i)
    (hblk : ∀ (t : Fin kt → Fin d) (p : Path J₀ ((withReaders T.signature).input a.1))
      (q : Path J₀ ((withReaders T.signature).output a.1)),
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p = some q →
      ∀ o i, LabelsFit Φ (someL σ') _ q o → LabelsFit Φ (someL σ') _ p i →
        tagBlock (e := e) legs idx Ψ a t p o i =
          κ (gate t (p 0) (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
            (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))) * U (p 0) (gr t) o i)
    (hfit : ∀ (t : Fin kt → Fin d) (p : Path J₀ ((withReaders T.signature).input a.1))
      (q : Path J₀ ((withReaders T.signature).output a.1)),
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p = some q →
      ∀ o i, U (p 0) (gr t) o i ≠ 0 → LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i)
    (hlaw : ∀ (t : Fin kt → Fin d) (p : Path J₀ ((withReaders T.signature).input a.1))
      (q : Path J₀ ((withReaders T.signature).output a.1)), EndsAgree p q →
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p ≠ some q →
      ∀ o i, LabelsFit Φ (someL σ') _ q o → LabelsFit Φ (someL σ') _ p i →
        tagBlock (e := e) legs idx Ψ a t p o i = 0) :
    LFormP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e) a (kt := kt) Fr legs idx
      Ψ := by
  have hinjS := toListS_tupCoords_injective_fit Φ (someL σ') crd (sOf ρ) Fr.gr tup Fr.pos htotL
  refine lformP_of_units ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par a Fr tup hB legs idx Ψ
    (fun t l ys xs => gate t l ys xs * (sg ys xs * posVal (cond l (gr t)) pos (Ms l (gr t)) ys xs)) hU hlaw
    fun t p q hl o i ho hi => ?_
  rw [hblk t p q hl o i ho hi, map_mul]
  by_cases hg : gate t (p 0) (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)) = 0
  · rw [hg, map_zero, zero_mul, zero_mul]
  · congr 1
    have hincl' : ∀ o i, ∃ c', κ c' = κ (sg (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))) * U (p 0) (gr t) o i := by
      intro o i
      obtain ⟨c₀, hc₀⟩ := hincl (p 0) (gr t) o i
      exact ⟨sg (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)) * c₀, by rw [map_mul, hc₀]⟩
    have hB' := block_eq_posVal_keyedOn κ (adm := fun ys xs => gate t (p 0) ys xs ≠ 0) (hdet _ _)
      (fun o i h => hpat _ _ o i (right_ne_zero_of_mul h)) (hkey t (p 0))
      (fun o o' => hinjS _ q o o') (fun i i' => hinjS _ p i i')
      (fun o i h => hfit t p q hl o i (right_ne_zero_of_mul h)) hincl' o i ho hi hg
    rw [hlet, map_mul, ← hB', ← mul_assoc, ← map_mul, hsg, map_one, one_mul]

omit [Fintype G] in
/-- **The output condition of a plain atom with a two-letter output word from letters read off the union of its
blocks by keys**: when a nonzero entry of the program at the label of the left face has a nonzero gate and a nonzero
value of the letters (`hker`), and the nonzero entries of the union fit the label paths of the law (`hfit`), the output
tuple of the entry is in the support along the output path. -/
theorem loutP_two_of_union_keys (k : CompiledRole N W) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hsp : ∀ x (l l' : J₀) (g : G) (ι' : Fin (sOf ρ x) → Fin n),
      Fr.sp x l l' g ι' ↔ TupleSp Φ (someL σ') (sOf ρ) Fr.gr tup x l l' g ι')
    (a b : Fin T.letters) (g₁ g₂ : (Fin kt → Fin d) → G)
    (hout : (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)) = [a, b]) (hposa : 0 < sOf ρ a)
    (hposb : 0 < sOf ρ b)
    {m : ℕ} (c : Fin m) (cond : J₀ → G → List (Fin sd) → List (Fin sd) → Prop)
    (pos : Fin m → List (Fin sd) → List (Fin sd) → Fin n × Fin n)
    (Ms : J₀ → G → Fin m → Matrix (Fin n) (Fin n) Lp.K) (gr : (Fin kt → Fin d) → G)
    (gate : (Fin kt → Fin d) → J₀ → List (Fin sd) → List (Fin sd) → Lp.K)
    (sg : List (Fin sd) → List (Fin sd) → Lp.K)
    (U : J₀ → G →
      Matrix (WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
        (WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)))) ℂ)
    (hlet : ∀ l g, Ms l g = keyLetters κ pos c
      (fun o i => κ (sg (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))) * U l g o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hdet : ∀ l g ys xs ys' xs', cond l g ys xs → cond l g ys' xs' → (∀ j, pos j ys xs = pos j ys' xs') →
      ys = ys' ∧ xs = xs')
    (hpat : ∀ l g o i, U l g o i ≠ 0 →
      cond l g (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hfun : ∀ l g o i o' i', U l g o i ≠ 0 → U l g o' i' ≠ 0 → ∀ j, j ≠ c →
      (pos j (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
          (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))).2 =
        (pos j (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o'))
          (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i'))).2 →
      (pos j (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
          (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))).1 =
        (pos j (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o'))
          (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i'))).1)
    (hin : ∀ t l ys xs o i, gate t l ys xs ≠ 0 → U l (gr t) o i ≠ 0 →
      (pos c ys xs).2 = (pos c (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
          (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))).2 → ∀ j, j ≠ c →
      (pos j ys xs).2 = (pos j (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
          (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))).2)
    (hker : ∀ (t : Fin kt → Fin d) (l : J₀) (ι₁ : Fin (sOf ρ a) → Fin n) (ι₂ : Fin (sOf ρ b) → Fin n)
      (xs : List (Fin sd)),
      κ (kern par (roleProgAtP ρ tagTr lineR trXL crd frL frRL frSh plainML k t refs l)
        (digits (sOf ρ) a (trCoord crd (g₁ t) ι₁) ++ digits (sOf ρ) b (trCoord crd (g₂ t) ι₂)) xs) ≠ 0 →
      gate t l (digits (sOf ρ) a (trCoord crd (g₁ t) ι₁) ++ digits (sOf ρ) b (trCoord crd (g₂ t) ι₂)) xs ≠ 0 ∧
        posVal (cond l (gr t)) pos (Ms l (gr t))
          (digits (sOf ρ) a (trCoord crd (g₁ t) ι₁) ++ digits (sOf ρ) b (trCoord crd (g₂ t) ι₂)) xs ≠ 0)
    (hfit : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))),
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (Fin.castAdd T.letters (ρ.coupon k), refs)
        p = some q →
      ∀ o i, U (p 0) (gr t) o i ≠ 0 → LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i) :
    LOutTwoP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) k (kt := kt) refs Fr a b g₁ g₂ := by
  intro t p q hl ι₁ ι₂ xs hk
  obtain ⟨hg, hv⟩ := hker t (p 0) ι₁ ι₂ xs hk
  rw [hlet] at hv
  obtain ⟨o, i, hne, hy, -⟩ := exists_of_posVal_ne_union κ (adm := fun ys xs => gate t (p 0) ys xs ≠ 0) (hdet _ _)
    (fun o i h => hpat _ _ o i (right_ne_zero_of_mul h))
    (fun o i o' i' h h' => hfun _ _ o i o' i' (right_ne_zero_of_mul h) (right_ne_zero_of_mul h'))
    (fun ys xs o i h h' => hin t (p 0) ys xs o i h (right_ne_zero_of_mul h')) hg hv
  obtain ⟨hfq, -⟩ := hfit t p q hl o i (right_ne_zero_of_mul hne)
  obtain ⟨t₁, t₂, hdec, hl1, hl2⟩ := toListS_tupCoords_two_fit Φ (someL σ') crd (sOf ρ) Fr.gr tup a b hout o q hfq
  rw [hdec, digits_trCoord, digits_trCoord] at hy
  obtain ⟨h1, h2⟩ := List.append_inj hy (by simp)
  have hf1 := List.ofFn_injective h1
  have hf2 := List.ofFn_injective h2
  have hj1 : ∀ j, grT Φ (someL σ') Fr.gr a t₁ = g₁ t ∧ tupT Φ (someL σ') (sOf ρ) tup a t₁ j = ι₁ j :=
    fun j => Prod.mk.inj (crd.injective (congrFun hf1 j))
  have hj2 : ∀ j, grT Φ (someL σ') Fr.gr b t₂ = g₂ t ∧ tupT Φ (someL σ') (sOf ρ) tup b t₂ j = ι₂ j :=
    fun j => Prod.mk.inj (crd.injective (congrFun hf2 j))
  refine ⟨?_, ?_⟩
  · rw [← (Prod.mk.inj hl1).1, ← (Prod.mk.inj hl1).2, hsp]
    exact ⟨((totEquiv Φ (someL σ') a).symm t₁).2, (hj1 ⟨0, hposa⟩).1, funext fun j => (hj1 j).2⟩
  · rw [← (Prod.mk.inj hl2).1, ← (Prod.mk.inj hl2).2, hsp]
    exact ⟨((totEquiv Φ (someL σ') b).symm t₂).2, (hj2 ⟨0, hposb⟩).1, funext fun j => (hj2 j).2⟩

omit [Fintype G] in
/-- **The input condition of a plain atom with a two-letter input word from letters read off the union of its blocks
by keys.** -/
theorem lkillP_two_of_union_keys (k : CompiledRole N W) {kt : ℕ} (refs : TagRefs)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hsp : ∀ x (l l' : J₀) (g : G) (ι' : Fin (sOf ρ x) → Fin n),
      Fr.sp x l l' g ι' ↔ TupleSp Φ (someL σ') (sOf ρ) Fr.gr tup x l l' g ι')
    (a b : Fin T.letters) (ga gb : (Fin kt → Fin d) → G)
    (hinw : (withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)) = [a, b]) (hposa : 0 < sOf ρ a)
    (hposb : 0 < sOf ρ b)
    {m : ℕ} (c : Fin m) (cond : J₀ → G → List (Fin sd) → List (Fin sd) → Prop)
    (pos : Fin m → List (Fin sd) → List (Fin sd) → Fin n × Fin n)
    (Ms : J₀ → G → Fin m → Matrix (Fin n) (Fin n) Lp.K) (gr : (Fin kt → Fin d) → G)
    (gate : (Fin kt → Fin d) → J₀ → List (Fin sd) → List (Fin sd) → Lp.K)
    (sg : List (Fin sd) → List (Fin sd) → Lp.K)
    (U : J₀ → G →
      Matrix (WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k))))
        (WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)))) ℂ)
    (hlet : ∀ l g, Ms l g = keyLetters κ pos c
      (fun o i => κ (sg (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))) * U l g o i)
      (fun o => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
      (fun i => toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hdet : ∀ l g ys xs ys' xs', cond l g ys xs → cond l g ys' xs' → (∀ j, pos j ys xs = pos j ys' xs') →
      ys = ys' ∧ xs = xs')
    (hpat : ∀ l g o i, U l g o i ≠ 0 →
      cond l g (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hfun : ∀ l g o i o' i', U l g o i ≠ 0 → U l g o' i' ≠ 0 → ∀ j, j ≠ c →
      (pos j (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
          (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))).2 =
        (pos j (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o'))
          (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i'))).2 →
      (pos j (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
          (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))).1 =
        (pos j (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o'))
          (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i'))).1)
    (hin : ∀ t l ys xs o i, gate t l ys xs ≠ 0 → U l (gr t) o i ≠ 0 →
      (pos c ys xs).2 = (pos c (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
          (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))).2 → ∀ j, j ≠ c →
      (pos j ys xs).2 = (pos j (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
          (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i))).2)
    (hker : ∀ (t : Fin kt → Fin d) (l : J₀) (ιa : Fin (sOf ρ a) → Fin n) (ιb : Fin (sOf ρ b) → Fin n)
      (ys : List (Fin sd)),
      κ (kern par (roleProgAtP ρ tagTr lineR trXL crd frL frRL frSh plainML k t refs l)
        ys (digits (sOf ρ) a (trCoord crd (ga t) ιa) ++ digits (sOf ρ) b (trCoord crd (gb t) ιb))) ≠ 0 →
      gate t l ys (digits (sOf ρ) a (trCoord crd (ga t) ιa) ++ digits (sOf ρ) b (trCoord crd (gb t) ιb)) ≠ 0 ∧
        posVal (cond l (gr t)) pos (Ms l (gr t))
          ys (digits (sOf ρ) a (trCoord crd (ga t) ιa) ++ digits (sOf ρ) b (trCoord crd (gb t) ιb)) ≠ 0)
    (hfit : ∀ (t : Fin kt → Fin d)
      (p : Path J₀ ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k))))
      (q : Path J₀ ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)))),
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) (Fin.castAdd T.letters (ρ.coupon k), refs)
        p = some q →
      ∀ o i, U (p 0) (gr t) o i ≠ 0 → LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i) :
    LKillTwoP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML par (κ := κ) k (kt := kt) refs Fr a b ga gb := by
  intro t p q hl ιa ιb ys hk
  obtain ⟨hg, hv⟩ := hker t (p 0) ιa ιb ys hk
  rw [hlet] at hv
  obtain ⟨o, i, hne, -, hx⟩ := exists_of_posVal_ne_union κ (adm := fun ys xs => gate t (p 0) ys xs ≠ 0) (hdet _ _)
    (fun o i h => hpat _ _ o i (right_ne_zero_of_mul h))
    (fun o i o' i' h h' => hfun _ _ o i o' i' (right_ne_zero_of_mul h) (right_ne_zero_of_mul h'))
    (fun ys xs o i h h' => hin t (p 0) ys xs o i h (right_ne_zero_of_mul h')) hg hv
  obtain ⟨-, hfp⟩ := hfit t p q hl o i (right_ne_zero_of_mul hne)
  obtain ⟨t₁, t₂, hdec, hl1, hl2⟩ := toListS_tupCoords_two_fit Φ (someL σ') crd (sOf ρ) Fr.gr tup a b hinw i p hfp
  rw [hdec, digits_trCoord, digits_trCoord] at hx
  obtain ⟨h1, h2⟩ := List.append_inj hx (by simp)
  have hf1 := List.ofFn_injective h1
  have hf2 := List.ofFn_injective h2
  have hj1 : ∀ j, grT Φ (someL σ') Fr.gr a t₁ = ga t ∧ tupT Φ (someL σ') (sOf ρ) tup a t₁ j = ιa j :=
    fun j => Prod.mk.inj (crd.injective (congrFun hf1 j))
  have hj2 : ∀ j, grT Φ (someL σ') Fr.gr b t₂ = gb t ∧ tupT Φ (someL σ') (sOf ρ) tup b t₂ j = ιb j :=
    fun j => Prod.mk.inj (crd.injective (congrFun hf2 j))
  refine ⟨?_, ?_⟩
  · rw [← (Prod.mk.inj hl1).1, ← (Prod.mk.inj hl1).2, hsp]
    exact ⟨((totEquiv Φ (someL σ') a).symm t₁).2, (hj1 ⟨0, hposa⟩).1, funext fun j => (hj1 j).2⟩
  · rw [← (Prod.mk.inj hl2).1, ← (Prod.mk.inj hl2).2, hsp]
    exact ⟨((totEquiv Φ (someL σ') b).symm t₂).2, (hj2 ⟨0, hposb⟩).1, funext fun j => (hj2 j).2⟩

end Frames

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
