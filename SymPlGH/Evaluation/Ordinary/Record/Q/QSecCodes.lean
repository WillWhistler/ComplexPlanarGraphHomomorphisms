module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCmpLabelData
public import SymPlGH.Evaluation.Ordinary.Record.Q.QSecWords

@[expose] public section

attribute [local simp] Function.swap

/-!
# The sector law of the local matrix parts of the codes

Section 17 (Clifford summands: the sectors of the ports of an atom differ by the fixed shifts of its
role), Lemma 17.27 (Clifford summands).

A matrix has its sectors at the offsets `δo`, `δi` and the twist `τ` (`EntrySec`) when each nonzero entry has the
twist plus the offset as sector at every position of type `X` of its two words, and the twist zero when no position is
of type `X`. This passes to matrices transported along equal words, to conjugate transposes with the offsets
exchanged, and to the blocks at an optional output path (`entrySec_castMatW`, `entrySec_transpose_map`,
`entrySec_optBlk`). When the matrix parts of the forgotten atoms have their sectors at offsets read at the outer labels
of their label paths and the matrix parts of the cups at their own offsets, the local matrix parts of every code have
their sectors at the offsets of the code (`qCodeδ`, `entrySec_qM₀C`), so they satisfy the sector law at the offsets of
the words of the codes (`secLaw_qM₀C`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix
open scoped Matrix BigOperators

namespace LabelProp

section Entry

variable {n : ℕ} (isX : Fin n → Prop) [DecidablePred isX] {dS : Fin n → ℕ} (rdS : ∀ x, Fin (dS x) → Fin 2)
  {K : Type} [CommRing K]

/-- **The sectors of the entries of a matrix** at the offsets `δo`, `δi` and the twist `τ`. -/
def EntrySec {u v : List (Fin n)} (δo δi : ℕ → Fin 2) (τ : Fin 2) (X : Matrix (WordIdx dS v) (WordIdx dS u) K) :
    Prop :=
  ∀ o i, X o i ≠ 0 → SecAt isX rdS v o δo τ ∧ SecAt isX rdS u i δi τ ∧ (NoX isX v → NoX isX u → τ = 0)

variable {isX rdS}

/-- Casting preserves the sector law. -/
theorem entrySec_castMatW {u u' v v' : List (Fin n)} (hu : u = u') (hv : v = v') {δo δi : ℕ → Fin 2} {τ : Fin 2}
    {X : Matrix (WordIdx dS v) (WordIdx dS u) K} (h : EntrySec isX rdS δo δi τ X) :
    EntrySec isX rdS δo δi τ (castMatW hu hv X) := by
  subst hu; subst hv; exact h

/-- The zero matrix satisfies every sector law. -/
theorem entrySec_zero {u v : List (Fin n)} (δo δi : ℕ → Fin 2) (τ : Fin 2) :
    EntrySec isX rdS δo δi τ (0 : Matrix (WordIdx dS v) (WordIdx dS u) K) :=
  fun _ _ h => absurd rfl h

/-- Optional blocks satisfy the sector law when their contents do. -/
theorem entrySec_optBlk {u v : List (Fin n)} {P : Type} (op : Option P)
    (F : P → Matrix (WordIdx dS v) (WordIdx dS u) K) {δo δi : ℕ → Fin 2} {τ : Fin 2}
    (h : ∀ q, EntrySec isX rdS δo δi τ (F q)) : EntrySec isX rdS δo δi τ (optBlk op F) := by
  cases op with
  | none => exact entrySec_zero δo δi τ
  | some q => exact h q

/-- Conjugate transposition preserves the sector law. -/
theorem entrySec_transpose_map {u v : List (Fin n)} (σ : K →+* K) {δo δi : ℕ → Fin 2} {τ : Fin 2}
    {X : Matrix (WordIdx dS v) (WordIdx dS u) K} (h : EntrySec isX rdS δo δi τ X) :
    EntrySec isX rdS δi δo τ (Xᵀ.map σ) := by
  intro o i hne
  have hne' : X i o ≠ 0 := fun h0 => hne (by simp [h0])
  obtain ⟨h1, h2, h3⟩ := h i o hne'
  exact ⟨h2, h1, fun a b => h3 b a⟩

end Entry

section Tables

variable {n : ℕ} (isX : Fin n → Prop) [DecidablePred isX] {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {Kc : KronCoords n J₀} {A : Type} {inp out : A → List (Fin n)}
  {Ψk : ∀ k (_ _ : J₀), Matrix (WordIdx Kc.dim (out k)) (WordIdx Kc.dim (inp k)) ℂ}
  {C : QCoordsK Kc} {sd : ℕ} {s : Fin n → ℕ} (W₀ : ∀ x (_ _ : J₀), Matrix (Fin (sd ^ s x)) (Fin (C.dim₀ x)) ℂ)
  (sec : ∀ x, Fin (C.dim₀ x) → Fin 2) (rdS : ∀ x, Fin (sd ^ s x) → Fin 2)
  {K : Type} [Field K] (κ : K →+* ℂ)

/-- If the lift of `z` is nonzero, so is `z`. -/
theorem ne_zero_of_liftK_ne {z : ℂ} (h : liftK κ z ≠ 0) : z ≠ 0 := by
  rintro rfl
  apply h
  have h0 : ∃ c, κ c = 0 := ⟨0, map_zero κ⟩
  unfold liftK
  rw [dite_eq_left_of_eq_true (eq_true h0)]
  exact κ.injective (h0.choose_spec.trans (map_zero κ).symm)

include rdS in
/-- **The sectors of the tables of the matrix parts** (Section 17: the same frames on the two ends of a matched wire):
when the frames of the letters relate the sectors of their two sides and every nonzero matrix part of the split has
its sectors at offsets read at the outer labels, so does every table of a matrix part, at the outer labels of its
path. -/
theorem entrySec_qM₀TableK (hW : ∀ x l l' c t, W₀ x l l' c t ≠ 0 → rdS x c = sec x t) (S : QSplitK Kc Ψk C)
    (δo δi : A → J₀ → J₀ → ℕ → Fin 2)
    (hS : ∀ k a c τ j i, S.M₀ k a c τ j i ≠ 0 → SecAt isX sec (out k) j (δo k a c) τ ∧
      SecAt isX sec (inp k) i (δi k a c) τ ∧ (NoX isX (out k) → NoX isX (inp k) → τ = 0))
    (k : A) (p : Path J₀ (inp k)) (q : Path J₀ (out k)) (τ : Fin 2) :
    EntrySec isX rdS (δo k (p 0) (p (Fin.last _))) (δi k (p 0) (p (Fin.last _))) τ (qM₀TableK W₀ κ S k p q τ) := by
  classical
  intro o i hne
  have h1 : qConjBlkK W₀ S k p q τ o i ≠ 0 := ne_zero_of_liftK_ne κ hne
  obtain ⟨j, i', hj, hb, hi⟩ := exists_of_conj_mul_ne _ _ _ o i h1
  have hM : S.M₀ k (p 0) (p (Fin.last _)) τ j i' ≠ 0 := by
    unfold QSplitK.blk₀ at hb
    split_ifs at hb
    · exact hb
    · exact absurd rfl hb
  obtain ⟨ho, hi2, h0⟩ := hS k _ _ τ j i' hM
  have eo := posSec_of_wordFrame W₀ rdS sec hW (out k) q o j hj
  have ei := posSec_of_wordFrame W₀ rdS sec hW (inp k) p i i' hi
  refine ⟨fun m hm hx => ?_, fun m hm hx => ?_, h0⟩
  · rw [eo m]; exact ho m hm hx
  · rw [ei m]; exact hi2 m hm hx

end Tables

section TupleSec

variable {n : ℕ} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {dim₀ : Fin n → ℕ}
  (lab₀ : ∀ x, Fin (dim₀ x) → J₀ × J₀) {G : Type} [DecidableEq G] {k sd : ℕ} (crd : G × Fin k ↪ Fin sd)
  (s : Fin n → ℕ) (gr₀ : ∀ x, Fin (dim₀ x) → G) (tup₀ : ∀ x, Fin (dim₀ x) → Fin (s x) → Fin k)
  (sec : ∀ x, Fin (dim₀ x) → Fin 2)

end TupleSec

end LabelProp

namespace Ribbon

section Codes

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L} (ρ : CompiledRoles Tb N W)
  (roleOf : Fin Tb.signature.coupons → CompiledRole N W) [NeZero Tb.letters]
  {D : ℕ} [NeZero D] (tagTr : Fin D → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  {kt : ℕ} {K : Type} [CommRing K]
  (isX : Fin Tb.letters → Prop) [DecidablePred isX]
  {sdT : ℕ} (sc : Fin Tb.letters → ℕ) (rdS : ∀ x, Fin (strandDim (d := sdT) sc x) → Fin 2)
  (M₀s : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature),
    Path J₀ ((withReaders Tb.signature).input a.1) → Path J₀ ((withReaders Tb.signature).output a.1) → Fin 2 →
    Matrix (WordIdx (strandDim (d := sdT) sc) ((withReaders Tb.signature).output a.1))
      (WordIdx (strandDim (d := sdT) sc) ((withReaders Tb.signature).input a.1)) K)
  (cM₀ : ∀ x : CompiledLetter N, J₀ → J₀ → Fin 2 →
    Matrix (WordIdx (strandDim (d := sdT) sc) [ρ.letter (CompiledLetter.dualL x), ρ.letter x])
      (WordIdx (strandDim (d := sdT) sc) ([] : List (Fin Tb.letters))) K)
  (σ : K →+* K)
  (δ : (Fin kt → Fin D) → ∀ a : RefAtom (withReaders Tb.signature), J₀ → J₀ →
    Fin ((withReaders Tb.signature).output a.1).length ⊕ Fin ((withReaders Tb.signature).input a.1).length → Fin 2)
  (δcup : Fin Tb.letters → ℕ → Fin 2)

/-- **The offsets of the output and input positions of an unreflected code** at an exterior label and two tuples:
for a coded coupon the offsets of its forgotten atom at the tuple its tag references read and the outer labels of the
label path of its label references, for the cup of a letter its offsets. -/
def qCodeδ (a b : Fin kt → Fin D) (x : J₀) (i : Fin ((withReaders Tb.signature).coupons + Tb.letters))
    (rs : TagRefsL (1 + 2 * N)) : (ℕ → Fin 2) × (ℕ → Fin 2) :=
  Fin.addCases (motive := fun _ => (ℕ → Fin 2) × (ℕ → Fin 2))
    (fun k =>
      let p := wiresPath (tagSteps tagTr) (codeTrOf lineR) (wiresLabel (tagSteps tagTr) (codeTrOf lineR) x
        (rs.2.1.map (refLab (List.ofFn a, List.ofFn b)))) (rs.2.2.map (refLab (List.ofFn a, List.ofFn b)))
        (w := (withReaders Tb.signature).input k)
      (posOut (δ (cond rs.1.1.1 b a) (k, rs.1) (p 0) (p (Fin.last _))),
        posIn (δ (cond rs.1.1.1 b a) (k, rs.1) (p 0) (p (Fin.last _)))))
    (fun a' => (δcup a', fun _ => 0)) i

/-- **The offsets of the output positions of a code**: those of its atom, exchanged for a reflected code. -/
def qCodeδO (a b : Fin kt → Fin D) (x : J₀) (o : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N)) :
    ℕ → Fin 2 :=
  if o.1 then (qCodeδ tagTr lineR δ δcup a b x o.2.1 o.2.2).2 else (qCodeδ tagTr lineR δ δcup a b x o.2.1 o.2.2).1

/-- **The offsets of the input positions of a code.** -/
def qCodeδI (a b : Fin kt → Fin D) (x : J₀) (o : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N)) :
    ℕ → Fin 2 :=
  if o.1 then (qCodeδ tagTr lineR δ δcup a b x o.2.1 o.2.2).1 else (qCodeδ tagTr lineR δ δcup a b x o.2.1 o.2.2).2

variable (hM₀s : ∀ t a p q τ, EntrySec isX rdS (posOut (δ t a (p 0) (p (Fin.last _))))
    (posIn (δ t a (p 0) (p (Fin.last _)))) τ (M₀s t a p q τ))
  (hcup : ∀ a' p q τ, EntrySec isX rdS (δcup a') (fun _ => 0) τ
    (qCupBase ρ (fun x l m => cM₀ x l m τ) a' p q))

include hM₀s hcup in
/-- The local generators satisfy the sector law. -/
theorem entrySec_qLocGen (a b : Fin kt → Fin D) (x : J₀) (i : Fin ((withReaders Tb.signature).coupons + Tb.letters))
    (rs : TagRefsL (1 + 2 * N)) (τ : Fin 2) :
    EntrySec isX rdS (qCodeδ tagTr lineR δ δcup a b x i rs).1 (qCodeδ tagTr lineR δ δcup a b x i rs).2 τ
      (qLocGen ρ roleOf tagTr lineR (fun t a p q => M₀s t a p q τ) (fun x l m => cM₀ x l m τ) a b x i rs) := by
  induction i using Fin.addCases with
  | left k =>
    rw [qLocGen, qCodeδ, Fin.addCases_left, Fin.addCases_left]
    exact entrySec_castMatW _ _ (entrySec_optBlk _ _ fun q => hM₀s _ _ _ q τ)
  | right a' =>
    rw [qLocGen, qCodeδ, Fin.addCases_right, Fin.addCases_right]
    exact entrySec_castMatW _ _ (hcup a' _ _ τ)

include hM₀s hcup in
/-- **The local matrix parts of every code have their sectors at the offsets of the code** (Lemma 17.27 type Q). -/
theorem entrySec_qM₀C (a b : Fin kt → Fin D) (x : J₀)
    (o : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N)) (τ : Fin 2) :
    EntrySec isX rdS (qCodeδO tagTr lineR δ δcup a b x o) (qCodeδI tagTr lineR δ δcup a b x o) τ
      (qM₀C ρ roleOf tagTr lineR sc M₀s cM₀ σ a b x o τ) := by
  obtain ⟨_ | _, i, rs⟩ := o
  · exact entrySec_qLocGen ρ roleOf tagTr lineR isX sc rdS M₀s cM₀ δ δcup hM₀s hcup a b x i rs τ
  · exact entrySec_transpose_map σ
      (entrySec_qLocGen ρ roleOf tagTr lineR isX sc rdS M₀s cM₀ δ δcup hM₀s hcup a b x i rs τ)

include hM₀s hcup in
/-- **The sector law of the local matrix parts of the codes** (Lemma 17.27, Clifford summands) at the offsets of the
words of the codes, the letters of type `X` carrying a slot. -/
theorem secLaw_qM₀C (nb : Fin Tb.letters → ℕ) (hnbX : ∀ x, isX x → nb x ≠ 0) (a b : Fin kt → Fin D) (x : J₀) :
    SecLaw nb (secRdOf nb rdS)
      (fun o => wordOff nb isX (qOutQ ρ o) (qCodeδO tagTr lineR δ δcup a b x o) ++
        wordOff nb isX (qInpQ ρ o) (qCodeδI tagTr lineR δ δcup a b x o))
      (qM₀C ρ roleOf tagTr lineR sc M₀s cM₀ σ a b x) :=
  secLaw_of_words nb isX rdS hnbX _ _ _ fun o τ j i hne =>
    entrySec_qM₀C ρ roleOf tagTr lineR isX sc rdS M₀s cM₀ σ δ δcup hM₀s hcup a b x o τ j i hne

end Codes

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
