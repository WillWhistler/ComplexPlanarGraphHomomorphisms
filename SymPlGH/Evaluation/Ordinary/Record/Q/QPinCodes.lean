module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QOffCells
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCodesGood
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QPinRoles

@[expose] public section

attribute [local simp] Function.swap

/-!
# The fixed twists of the codes

Section 17 (the line endpoint fixes the sector), Lemma 17.27 (Clifford summands).

A matrix has its twist fixed by an optional twist (`TwistFixed`) when every nonzero entry sits at that twist; this
passes to transports, conjugate transposes, blocks at an optional output path and the tables of the matrix parts read in
frames (`twistFixed_castMatW`, `twistFixed_transpose_map`, `twistFixed_optBlk`, `twistFixed_qM₀TableK`). When the matrix
parts of the forgotten atoms have their twists fixed by pins read at the tuple and the outer labels, the local matrix
parts of the codes have their twists fixed by the pins of the codes (`qCodePin`, `pinLaw_qM₀C`). The pins of the good
codes are a finite cell (`pinCell`, `qCellAt_pinCell`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix

namespace LabelProp

section Fixed

variable {n : ℕ} {dS : Fin n → ℕ} {K : Type} [CommRing K]

/-- **The twist of a matrix fixed by an optional twist**: every nonzero entry sits at that twist. -/
def TwistFixed {u v : List (Fin n)} (pin : Option (Fin 2)) (τ : Fin 2) (X : Matrix (WordIdx dS v) (WordIdx dS u) K) :
    Prop :=
  ∀ o i, X o i ≠ 0 → ∀ f, pin = some f → τ = f

/-- Casting preserves fixed twists. -/
theorem twistFixed_castMatW {u u' v v' : List (Fin n)} (hu : u = u') (hv : v = v') {pin : Option (Fin 2)}
    {τ : Fin 2} {X : Matrix (WordIdx dS v) (WordIdx dS u) K} (h : TwistFixed pin τ X) :
    TwistFixed pin τ (castMatW hu hv X) := by
  subst hu; subst hv; exact h

/-- Every matrix has a fixed twist when there is no pin. -/
theorem twistFixed_none {u v : List (Fin n)} (τ : Fin 2) (X : Matrix (WordIdx dS v) (WordIdx dS u) K) :
    TwistFixed none τ X := fun _ _ _ _ h => absurd h (by simp)

/-- Optional blocks have fixed twists when their contents do. -/
theorem twistFixed_optBlk {u v : List (Fin n)} {P : Type} (op : Option P)
    (F : P → Matrix (WordIdx dS v) (WordIdx dS u) K) {pin : Option (Fin 2)} {τ : Fin 2}
    (h : ∀ q, TwistFixed pin τ (F q)) : TwistFixed pin τ (optBlk op F) := by
  cases op with
  | none => exact fun _ _ h0 => absurd rfl h0
  | some q => exact h q

/-- Conjugate transposition preserves fixed twists. -/
theorem twistFixed_transpose_map {u v : List (Fin n)} (σ : K →+* K) {pin : Option (Fin 2)} {τ : Fin 2}
    {X : Matrix (WordIdx dS v) (WordIdx dS u) K} (h : TwistFixed pin τ X) : TwistFixed pin τ (Xᵀ.map σ) := by
  intro o i hne
  exact h i o fun h0 => hne (by simp [h0])

end Fixed

section Tables

variable {n : ℕ} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {Kc : KronCoords n J₀} {A : Type} {inp out : A → List (Fin n)}
  {Ψk : ∀ k (_ _ : J₀), Matrix (WordIdx Kc.dim (out k)) (WordIdx Kc.dim (inp k)) ℂ}
  {C : QCoordsK Kc} {sd : ℕ} {s : Fin n → ℕ} (W₀ : ∀ x (_ _ : J₀), Matrix (Fin (sd ^ s x)) (Fin (C.dim₀ x)) ℂ)
  {K : Type} [Field K] (κ : K →+* ℂ)

/-- **The twists of the tables of the matrix parts are fixed** by the pins of the matrix parts of the split at the outer
labels. -/
theorem twistFixed_qM₀TableK (S : QSplitK Kc Ψk C) (pin : A → J₀ → J₀ → Option (Fin 2))
    (hS : ∀ k a c τ j i, S.M₀ k a c τ j i ≠ 0 → ∀ f, pin k a c = some f → τ = f)
    (k : A) (p : Path J₀ (inp k)) (q : Path J₀ (out k)) (τ : Fin 2) :
    TwistFixed (pin k (p 0) (p (Fin.last _))) τ (qM₀TableK W₀ κ S k p q τ) := by
  classical
  intro o i hne f hf
  have h1 : qConjBlkK W₀ S k p q τ o i ≠ 0 := ne_zero_of_liftK_ne κ hne
  obtain ⟨j, i', -, hb, -⟩ := exists_of_conj_mul_ne _ _ _ o i h1
  have hM : S.M₀ k (p 0) (p (Fin.last _)) τ j i' ≠ 0 := by
    unfold QSplitK.blk₀ at hb
    split_ifs at hb
    · exact hb
    · exact absurd rfl hb
  exact hS k _ _ τ j i' hM f hf

end Tables

end LabelProp

namespace Ribbon

section Codes

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W)
  (roleOf : Fin Tb.signature.coupons → CompiledRole N W) [NeZero Tb.letters]
  {D : ℕ} [NeZero D] (tagTr : Fin D → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  {kt : ℕ} {K : Type} [CommRing K]
  {sdT : ℕ} (sc : Fin Tb.letters → ℕ)
  (M₀s : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) → Fin 2 →
    Matrix (WordIdx (strandDim (d := sdT) sc) ((withReaders Tb.signature).output a.1))
      (WordIdx (strandDim (d := sdT) sc) ((withReaders Tb.signature).input a.1)) K)
  (cM₀ : ∀ x : CompiledLetter N, J₀ → J₀ → Fin 2 →
    Matrix (WordIdx (strandDim (d := sdT) sc) [ρ.letter (CompiledLetter.dualL x), ρ.letter x])
      (WordIdx (strandDim (d := sdT) sc) ([] : List (Fin Tb.letters))) K)
  (σ : K →+* K)
  (pinS : (Fin kt → Fin D) → RefAtom (withReaders Tb.signature) → J₀ → J₀ → Option (Fin 2))

/-- **The pin of a code** at an exterior label and two tuples: the pin of its forgotten atom at the tuple its tag
references read and the outer labels of the label path of its label references; none for a cup or cap. -/
def qCodePin (a b : Fin kt → Fin D) (x : J₀) (o : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N)) :
    Option (Fin 2) :=
  Fin.addCases (motive := fun _ => Option (Fin 2))
    (fun k =>
      let p := wiresPath (tagSteps tagTr) (codeTrOf lineR) (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x
        (o.2.2.2.1.map (refLab (List.ofFn a, List.ofFn b)))) (o.2.2.2.2.map (refLab (List.ofFn a, List.ofFn b)))
        (w := (withReaders Tb.signature).input k)
      pinS (cond o.2.2.1.1.1 b a) (k, o.2.2.1) (p 0) (p (Fin.last _)))
    (fun _ => none) o.2.1

variable (hM₀s : ∀ t a p q τ, TwistFixed (pinS t a (p 0) (p (Fin.last _))) τ (M₀s t a p q τ))

include hM₀s in
/-- **The pin law of the local matrix parts of the codes** (the hypothesis `hpl` of the label data). -/
theorem pinLaw_qM₀C (a b : Fin kt → Fin D) (x : J₀) :
    PinLaw (qCodePin tagTr lineR pinS a b x) (qM₀C ρ roleOf tagTr lineR sc M₀s cM₀ σ a b x) := by
  intro o τ j i hne f hf
  obtain ⟨bf, i₀, rs⟩ := o
  have key : TwistFixed (qCodePin tagTr lineR pinS a b x (false, i₀, rs)) τ
      (qLocGen ρ roleOf tagTr lineR (fun t a p q => M₀s t a p q τ) (fun x l m => cM₀ x l m τ) a b x i₀ rs) := by
    induction i₀ using Fin.addCases with
    | left k =>
      rw [qLocGen, qCodePin, Fin.addCases_left, Fin.addCases_left]
      exact twistFixed_castMatW _ _ (twistFixed_optBlk _ _ fun q => hM₀s _ _ _ q τ)
    | right a' =>
      rw [qCodePin, Fin.addCases_right]
      exact twistFixed_none τ _
  cases bf
  · exact key j i hne f hf
  · exact twistFixed_transpose_map σ key j i hne f (by rw [← hf]; rfl)

end Codes

section PinCell

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W)
  [NeZero Tb.letters] {D : ℕ} [NeZero D] (tagTr : Fin D → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  (pinC : Fin (withReaders Tb.signature).coupons → Config D → J₀ → J₀ → Option (Fin 2))

/-- **The cell of the pins**: the pin of a coupon kind at the configuration and the outer labels read from the label of
the left face and the first two inputs; none for a cup or cap. -/
def pinCell (_b : Bool) (i : Fin ((withReaders Tb.signature).coupons + Tb.letters)) (τ : Config D) (l : J₀)
    (v₀ v₁ : LabVal D (1 + 2 * N)) : Option (Fin 2) :=
  Fin.addCases (motive := fun _ => Option (Fin 2))
    (fun k => pinC k τ l (endLabel2 tagTr lineR ((withReaders Tb.signature).input k).length l v₀ v₁))
    (fun _ => none) i

variable {kt : ℕ}

/-- **The pin cell is the pin of the code** at a good code, the pins of the atoms being those of their coupons at the
configuration of their references. -/
theorem qCellAt_pinCell (hin : ∀ k, ((withReaders Tb.signature).input k).length ≤ 2) (a b : Fin kt → Fin D)
    (x : J₀) (o : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))
    (hg : CodeGood (T := Tb) (N := N) o) :
    qCellAt (tagSteps tagTr) (codeTrOf lineR) (pinCell tagTr lineR pinC) x (List.ofFn a, List.ofFn b) o =
      qCodePin tagTr lineR (fun t a' l d => pinC a'.1 (refConfig (List.ofFn t, List.ofFn t) a'.2) l d) a b x o := by
  obtain ⟨bf, i, rs⟩ := o
  unfold qCellAt pinCell qCodePin
  induction i using Fin.addCases with
  | left k =>
    simp only [Fin.addCases_left]
    obtain ⟨⟨h1, h2⟩, hl⟩ := hg k rfl
    have hc : (refConfigL (List.ofFn a, List.ofFn b) rs).1 =
        refConfig (List.ofFn (cond rs.1.1.1 b a), List.ofFn (cond rs.1.1.1 b a)) rs.1 :=
      refConfig_cond a b rs.1 h1 h2
    have hm : (rs.2.2.map (refLab (List.ofFn a, List.ofFn b))).length =
        ((withReaders Tb.signature).input k).length := by rw [List.length_map]; exact hl
    have hd : endLabel2 tagTr lineR ((withReaders Tb.signature).input k).length
        (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x (refConfigL (List.ofFn a, List.ofFn b) rs).2.1)
        ((refConfigL (List.ofFn a, List.ofFn b) rs).2.2.getD 0 labDflt)
        ((refConfigL (List.ofFn a, List.ofFn b) rs).2.2.getD 1 labDflt) =
      wiresLabel (tagSteps tagTr) (codeTrOf lineR)
        (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x (rs.2.1.map (refLab (List.ofFn a, List.ofFn b))))
        ((rs.2.2.map (refLab (List.ofFn a, List.ofFn b))).take ((withReaders Tb.signature).input k).length) := by
      unfold endLabel2 refConfigL
      rw [List.take_of_length_le (le_of_eq hm)]
      conv_rhs => rw [take_getD2 labDflt (rs.2.2.map (refLab (List.ofFn a, List.ofFn b))) (hm ▸ hin k)]
      rw [hm]
    rw [hc, hd]
    simp only [wiresPath, List.take_zero, wiresLabel_nil, Fin.val_last, Fin.val_zero]
    rfl
  | right a' => simp only [Fin.addCases_right]

end PinCell

section PinAtoms

variable {N : ℕ} {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L}
  (roleOf : Fin Tb.signature.coupons → CompiledRole N W)

/-- The fixed twist of an atom reads only the bits of the atom. -/
theorem atomPin_congr (uE uE' : RefAtom (withReaders Tb.signature) → Fin 2 × Fin 2)
    (k : Fin (withReaders Tb.signature).coupons) (r r' : TagRefs) (h : uE (k, r) = uE' (k, r')) :
    atomPin roleOf uE (k, r) = atomPin roleOf uE' (k, r') := by
  simp only [atomPin, h]

end PinAtoms

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
