module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBlockUnionQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitBlockKeys

/-!
# The matrix parts of a collected block of type Q keyed where the gate admits

See Lemma 17.27.

The strands of the matrix parts of a word of lines followed by one letter are those of the lines followed by those of
the last matrix part (`crdAt_lines_last`, `take_lines_last`). A matrix of matrix parts between a word of lines followed
by `A` and `A`, carrying the units of the row and the column slots of `A`, whose nonzero entries have both their
matrix parts of `A` in one of a family of sets on which the slots fix their strands, a strand fixing the set
(`hsep`), keeps the strands of `A` (`block_io₀`) and is keyed at its column letter on the strand lists whose strands of
`A` are those of matrix parts of one set (`block_keyedOn₀`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Ribbon Strand
open Matrix
open scoped Matrix Kronecker BigOperators

section LinesLast

variable {n : ℕ} {dim₀ : Fin n → ℕ} {G : Type} [Monoid G] [DecidableEq G] {k sd : ℕ} [NeZero k] [NeZero sd]
  (s : Fin n → ℕ) (crd : G × Fin k ↪ Fin sd) (gr₀ : ∀ x, Fin (dim₀ x) → G)
  (tup₀ : ∀ x, Fin (dim₀ x) → Fin (s x) → Fin k) {β : Type} (f : β → Fin n) (a : Fin n)

/-- **The strand of the matrix part of a one-letter word.** -/
theorem crdAt_single (i : WordIdx dim₀ [a]) (j : ℕ) (hj : j < s a) :
    crdAt crd (toListS s [a] (tupCoordsQ s gr₀ tup₀ crd [a] i)) j = tup₀ a i.1 ⟨j, hj⟩ := by
  change crdAt crd (digits (d := sd) s a (trCoord crd (gr₀ a i.1) (tup₀ a i.1)) ++ []) j = _
  rw [List.append_nil, digits_trCoord]
  exact crdAt_ofFn crd _ _ ⟨j, hj⟩

variable (hsf : ∀ b, s (f b) = 2)

include hsf in
/-- **The strands of `A` after the lines**: the strand of a word of lines followed by one letter after the two strands
of every line is the strand of its last matrix part. -/
theorem crdAt_lines_last : ∀ (ls : List β) (o : WordIdx dim₀ (ls.map f ++ [a])) (j : ℕ) (hj : j < s a),
    crdAt crd (toListS s _ (tupCoordsQ s gr₀ tup₀ crd _ o)) (2 * ls.length + j) =
      tup₀ a (lastIdx f a ls o) ⟨j, hj⟩ := by
  intro ls
  induction ls with
  | nil =>
    intro o j hj
    change crdAt crd (digits (d := sd) s a (trCoord crd (gr₀ a o.1) (tup₀ a o.1)) ++ []) (2 * 0 + j) = _
    rw [List.append_nil, digits_trCoord, Nat.mul_zero, Nat.zero_add]
    exact crdAt_ofFn crd _ _ ⟨j, hj⟩
  | cons b ls ih =>
    intro o j hj
    change crdAt crd (digits (d := sd) s (f b) (trCoord crd (gr₀ (f b) o.1) (tup₀ (f b) o.1)) ++
      toListS s _ (tupCoordsQ s gr₀ tup₀ crd _ o.2)) (2 * (ls.length + 1) + j) = tup₀ a (lastIdx f a ls o.2) ⟨j, hj⟩
    rw [show 2 * (ls.length + 1) + j = 2 + (2 * ls.length + j) by ring, crdAt_drop,
      List.drop_left' (by rw [length_digits, hsf])]
    exact ih o.2 j hj

include hsf in
/-- **The strands of the lines of a word of lines followed by one letter**, when every matrix part of a line has the
two strands `c₀`. -/
theorem take_lines_last (c₀ : Fin sd)
    (hline : ∀ b (x : Fin (dim₀ (f b))), (List.ofFn fun j => crd (gr₀ (f b) x, tup₀ (f b) x j)) = [c₀, c₀]) :
    ∀ (ls : List β) (o : WordIdx dim₀ (ls.map f ++ [a])),
      (toListS s _ (tupCoordsQ s gr₀ tup₀ crd _ o)).take (2 * ls.length) = ls.flatMap fun _ => [c₀, c₀] := by
  intro ls
  induction ls with
  | nil => intro o; rfl
  | cons b ls ih =>
    intro o
    change (digits (d := sd) s (f b) (trCoord crd (gr₀ (f b) o.1) (tup₀ (f b) o.1)) ++
      toListS s _ (tupCoordsQ s gr₀ tup₀ crd _ o.2)).take (2 * (ls.length + 1)) = [c₀, c₀] ++ _
    rw [digits_trCoord, hline b o.1, show 2 * (ls.length + 1) = 2 + 2 * ls.length by ring, List.take_add,
      List.take_left' (show ([c₀, c₀] : List (Fin sd)).length = 2 from rfl),
      List.drop_left' (show ([c₀, c₀] : List (Fin sd)).length = 2 from rfl)]
    exact congrArg (List.append [c₀, c₀]) (ih o.2)

include hsf in
/-- **The strand list of a word of lines followed by one letter**, when every matrix part of a line has the two strands
`c₀`: the strands of the lines followed by those of the last matrix part. -/
theorem toListS_lines_last (c₀ : Fin sd)
    (hline : ∀ b (x : Fin (dim₀ (f b))), (List.ofFn fun j => crd (gr₀ (f b) x, tup₀ (f b) x j)) = [c₀, c₀]) :
    ∀ (ls : List β) (o : WordIdx dim₀ (ls.map f ++ [a])),
      toListS s _ (tupCoordsQ s gr₀ tup₀ crd _ o) = (ls.flatMap fun _ => [c₀, c₀]) ++
        List.ofFn (fun j => crd (gr₀ a (lastIdx f a ls o), tup₀ a (lastIdx f a ls o) j)) := by
  intro ls
  induction ls with
  | nil =>
    intro o
    change digits (d := sd) s a (trCoord crd (gr₀ a o.1) (tup₀ a o.1)) ++ [] = [] ++ _
    rw [digits_trCoord, List.append_nil, List.nil_append]
    rfl
  | cons b ls ih =>
    intro o
    change digits (d := sd) s (f b) (trCoord crd (gr₀ (f b) o.1) (tup₀ (f b) o.1)) ++
      toListS s _ (tupCoordsQ s gr₀ tup₀ crd _ o.2) = ([c₀, c₀] ++ _) ++ _
    rw [digits_trCoord, hline b o.1, List.append_assoc]
    exact congrArg (List.append [c₀, c₀]) (ih o.2)

/-- **The matrix part of the last letter** of a matrix part of a word equal to a word of lines followed by one
letter. -/
def lastOfW {wo : List (Fin n)} (ls : List β) (hwo : wo = ls.map f ++ [a]) (o : WordIdx dim₀ wo) : Fin (dim₀ a) :=
  lastIdx f a ls (cast (congrArg (WordIdx dim₀) hwo) o)

/-- **The matrix part of a word equal to a one-letter word.** -/
def headOfW {wi : List (Fin n)} (hwi : wi = [a]) (i : WordIdx dim₀ wi) : Fin (dim₀ a) :=
  (cast (congrArg (WordIdx dim₀) hwi) i).1

/-- The last matrix part of a word in sets by position lies in the set of its position. -/
theorem wordIn₀_lastOfW {wo : List (Fin n)} (ls : List β) (hwo : wo = ls.map f ++ [a])
    (Q : ℕ → ∀ x : Fin n, Fin (dim₀ x) → Prop) (o : WordIdx dim₀ wo) (h : WordIn₀ Q wo o) :
    Q ls.length a (lastOfW f a ls hwo o) := by
  subst hwo
  induction ls generalizing Q with
  | nil => exact h.1
  | cons b ls ih => exact ih (fun m => Q (m + 1)) o.2 h.2

/-- The matrix part of a one-letter word in sets by position lies in the first set. -/
theorem wordIn₀_headOfW {wi : List (Fin n)} (hwi : wi = [a]) (Q : ℕ → ∀ x : Fin n, Fin (dim₀ x) → Prop)
    (i : WordIdx dim₀ wi) (h : WordIn₀ Q wi i) : Q 0 a (headOfW a hwi i) := by
  subst hwi
  exact h.1

/-- **The strand of the matrix part of a word equal to a one-letter word.** -/
theorem crdAt_singleW {wi : List (Fin n)} (hwi : wi = [a]) (i : WordIdx dim₀ wi) (j : ℕ) (hj : j < s a) :
    crdAt crd (toListS s wi (tupCoordsQ s gr₀ tup₀ crd wi i)) j = tup₀ a (headOfW a hwi i) ⟨j, hj⟩ := by
  subst hwi
  exact crdAt_single s crd gr₀ tup₀ a i j hj

include hsf in
/-- **The strands of `A` after the lines** of a word equal to a word of lines followed by one letter. -/
theorem crdAt_lines_lastW {wo : List (Fin n)} (ls : List β) (hwo : wo = ls.map f ++ [a]) (o : WordIdx dim₀ wo)
    (j : ℕ) (hj : j < s a) :
    crdAt crd (toListS s wo (tupCoordsQ s gr₀ tup₀ crd wo o)) (2 * ls.length + j) =
      tup₀ a (lastOfW f a ls hwo o) ⟨j, hj⟩ := by
  subst hwo
  exact crdAt_lines_last s crd gr₀ tup₀ f a hsf ls o j hj

include hsf in
/-- **The strands of the lines** of a word equal to a word of lines followed by one letter. -/
theorem take_lines_lastW (c₀ : Fin sd)
    (hline : ∀ b (x : Fin (dim₀ (f b))), (List.ofFn fun j => crd (gr₀ (f b) x, tup₀ (f b) x j)) = [c₀, c₀])
    {wo : List (Fin n)} (ls : List β) (hwo : wo = ls.map f ++ [a]) (o : WordIdx dim₀ wo) :
    (toListS s wo (tupCoordsQ s gr₀ tup₀ crd wo o)).take (2 * ls.length) = ls.flatMap fun _ => [c₀, c₀] := by
  subst hwo
  exact take_lines_last s crd gr₀ tup₀ f a hsf c₀ hline ls o

include hsf in
/-- **The strand list of a word equal to a word of lines followed by one letter.** -/
theorem toListS_lines_lastW (c₀ : Fin sd)
    (hline : ∀ b (x : Fin (dim₀ (f b))), (List.ofFn fun j => crd (gr₀ (f b) x, tup₀ (f b) x j)) = [c₀, c₀])
    {wo : List (Fin n)} (ls : List β) (hwo : wo = ls.map f ++ [a]) (o : WordIdx dim₀ wo) :
    toListS s wo (tupCoordsQ s gr₀ tup₀ crd wo o) = (ls.flatMap fun _ => [c₀, c₀]) ++
      List.ofFn (fun j => crd (gr₀ a (lastOfW f a ls hwo o), tup₀ a (lastOfW f a ls hwo o) j)) := by
  subst hwo
  exact toListS_lines_last s crd gr₀ tup₀ f a hsf c₀ hline ls o

/-- **The strand list of a word equal to a one-letter word.** -/
theorem toListS_singleW {wi : List (Fin n)} (hwi : wi = [a]) (i : WordIdx dim₀ wi) :
    toListS s wi (tupCoordsQ s gr₀ tup₀ crd wi i) =
      List.ofFn (fun j => crd (gr₀ a (headOfW a hwi i), tup₀ a (headOfW a hwi i) j)) := by
  subst hwi
  change digits (d := sd) s a (trCoord crd (gr₀ a i.1) (tup₀ a i.1)) ++ [] = _
  rw [digits_trCoord, List.append_nil]
  rfl

end LinesLast

section FibreLast

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {n : ℕ} {σ : Fin n → L} {β : Type}
  (f : β → Fin n) (a : Fin n)

/-- Coordinate tuples in sets by position lie in larger sets. -/
theorem wordIn_mono {Q Q' : ℕ → ∀ x : Fin n, Fin (pdim Φ σ x) → Prop} (h : ∀ m x t, Q m x t → Q' m x t) :
    ∀ (w : List (Fin n)) (o : WordIdx (pdim Φ σ) w), WordIn Q w o → WordIn Q' w o := by
  intro w
  induction w generalizing Q Q' with
  | nil => intro _ _; trivial
  | cons x w ih => intro o ho; exact ⟨h 0 x o.1 ho.1, ih (fun m => h (m + 1)) o.2 ho.2⟩

/-- **The last coordinate of a word of lines followed by one letter in the support of an operator at its position**,
at the labels of a fitting label path. -/
theorem wordIn_last_posOp (Q : ∀ x : Fin n, Matrix (Fin (pdim Φ σ x)) (Fin (pdim Φ σ x)) ℂ) :
    ∀ (ls : List β) {wo : List (Fin n)} (_ : wo = ls.map f ++ [a]) (q : Path J₀ wo) (o : WordIdx (pdim Φ σ) wo),
      LabelsFit Φ σ wo q o → InSupp (posOp wo (PosFam.single ls.length Q)) o →
      WordIn (fun m x t => m = ls.length → x = a ∧ InSupp (Q x) t ∧
        coordLabels Φ σ x t = (lab q m, lab q (m + 1))) wo o := by
  intro ls
  induction ls with
  | nil =>
    intro wo hwo q o hfit hS
    subst hwo
    refine ⟨fun _ => ⟨rfl, ?_, ?_⟩, trivial⟩
    · simpa [PosFam.single] using (inSupp_posOp_cons hS).1
    · rw [lab_zero]
      exact hfit.1.trans (Prod.ext rfl (lab_last q).symm)
  | cons b ls ih =>
    intro wo hwo q o hfit hS
    subst hwo
    have hS' := (inSupp_posOp_cons hS).2
    have hsh : PosFam.shift 1 (PosFam.single (b :: ls).length Q) = PosFam.single ls.length Q := by
      funext k
      simp only [PosFam.shift, PosFam.single, List.length_cons, Nat.add_right_cancel_iff]
    rw [hsh] at hS'
    have h := ih rfl (fun i => q i.succ) o.2 hfit.2 hS'
    refine ⟨fun hm => absurd hm (by simp), wordIn_mono (fun m x t ht hm => ?_) _ o.2 h⟩
    have hm' : m = ls.length := by simpa using hm
    obtain ⟨hx, hQ, hl⟩ := ht hm'
    refine ⟨hx, hQ, ?_⟩
    rw [hl]
    exact Prod.ext (lab_succ q m (by simp [hm'])) (lab_succ q (m + 1) (by simp [hm']))

end FibreLast

section BlockKeyed

variable {n : ℕ} {dim₀ : Fin n → ℕ} {G : Type} [Monoid G] [DecidableEq G] {k sd : ℕ} [NeZero k] [NeZero sd]
  (s : Fin n → ℕ) (crd : G × Fin k ↪ Fin sd) (gr₀ : ∀ x, Fin (dim₀ x) → G)
  (tup₀ : ∀ x, Fin (dim₀ x) → Fin (s x) → Fin k) {β : Type} (f : β → Fin n) (a : Fin n)
  (hsf : ∀ b, s (f b) = 2) (hsa : s a = 2)
  {Blk : Type} [DecidableEq Blk] {B : ℕ} (Acts : Fin n → Prop) [DecidablePred Acts]
  (Srow Scol : ∀ x : Fin n, Acts x → IdxShift (Fin (dim₀ x)) Blk B) (hA : Acts a)
  {V : Type} (Pv : V → Fin (dim₀ a) → Prop)

set_option hygiene false in
local notation "SOf" o:max => toListS s _ (tupCoordsQ s gr₀ tup₀ crd _ o)

set_option hygiene false in
local notation "J0" => (⟨0, by omega⟩ : Fin (s a))

set_option hygiene false in
local notation "J1" => (⟨1, by omega⟩ : Fin (s a))

include hsa in
/-- **The output `A` of a nonzero entry keeps the strands of its input** when the units of the row and the column slots
of `A` commute with the matrix (`hR`, `hC`) and both matrix parts of `A` of a nonzero entry lie in one set of a family
on which the slots fix their strands (`hent`, `hiR`, `hiC`). -/
theorem block_io₀ (ls : List β) {wo wi : List (Fin n)} (hwo : wo = ls.map f ++ [a]) (hwi : wi = [a])
    (Km : Matrix (WordIdx dim₀ wo) (WordIdx dim₀ wi) ℂ)
    (hmo : ls.length < wo.length) (hao : Acts wo[ls.length]) (hmi : 0 < wi.length) (hai : Acts wi[0])
    (hR : OpCommute (wordShift Acts Srow wo ls.length hmo hao) (wordShift Acts Srow wi 0 hmi hai) Km)
    (hC : OpCommute (wordShift Acts Scol wo ls.length hmo hao) (wordShift Acts Scol wi 0 hmi hai) Km)
    (hiR : ∀ v, IdxStrand₀ tup₀ a (Srow a hA) J0 (Pv v)) (hiC : ∀ v, IdxStrand₀ tup₀ a (Scol a hA) J1 (Pv v))
    (hent : ∀ o i, Km o i ≠ 0 → ∃ v, Pv v (headOfW a hwi i) ∧ Pv v (lastOfW f a ls hwo o))
    (o : WordIdx dim₀ wo) (i : WordIdx dim₀ wi) (he : Km o i ≠ 0) :
    tup₀ a (lastOfW f a ls hwo o) = tup₀ a (headOfW a hwi i) := by
  subst hwo hwi
  obtain ⟨v, hi, ho⟩ := hent o i he
  have hr := hR.support he (by
    rw [wordShift_lastIdx_live f a Acts Srow hA ls hmo hao o]
    exact (hiR v).1 _ ho)
  have hc := hC.support he (by
    rw [wordShift_lastIdx_live f a Acts Scol hA ls hmo hao o]
    exact (hiC v).1 _ ho)
  rw [(wordShift_lastIdx f a Acts Srow hA ls hmo hao o).1] at hr
  rw [(wordShift_lastIdx f a Acts Scol hA ls hmo hao o).1] at hc
  funext j
  rcases (by omega : j.val = 0 ∨ j.val = 1) with hj | hj
  · rw [show j = J0 from Fin.ext hj]
    exact (hiR v).2 _ _ ho hi hr.2
  · rw [show j = J1 from Fin.ext hj]
    exact (hiC v).2 _ _ ho hi hc.2

include hsf hsa in
/-- **A matrix between a word of lines followed by `A` and `A` is keyed at its column letter on admitted strand
lists** (Lemma 17.27):
when the units of the row and the column slots of `A` commute with it (`hR`, `hC`), the slots keep the strands off
their own (`hkR`, `hkC`), both matrix parts of `A` of a nonzero entry lie in one set of a family on which the slots
fix their strands (`hent`, `hiR`, `hiC`), a strand fixes the set (`hsep`), and the admitted strand lists carry on each
strand of `A` the strand of a matrix part of one set (`hadm`). -/
theorem block_keyedOn₀ (ls : List β) {wo wi : List (Fin n)} (hwo : wo = ls.map f ++ [a]) (hwi : wi = [a])
    (Km : Matrix (WordIdx dim₀ wo) (WordIdx dim₀ wi) ℂ)
    (hmo : ls.length < wo.length) (hao : Acts wo[ls.length]) (hmi : 0 < wi.length) (hai : Acts wi[0])
    (hR : OpCommute (wordShift Acts Srow wo ls.length hmo hao) (wordShift Acts Srow wi 0 hmi hai) Km)
    (hC : OpCommute (wordShift Acts Scol wo ls.length hmo hao) (wordShift Acts Scol wi 0 hmi hai) Km)
    (hkR : SlotKeeps₀ tup₀ a (Srow a hA) J0) (hkC : SlotKeeps₀ tup₀ a (Scol a hA) J1)
    (hiR : ∀ v, IdxStrand₀ tup₀ a (Srow a hA) J0 (Pv v)) (hiC : ∀ v, IdxStrand₀ tup₀ a (Scol a hA) J1 (Pv v))
    (hent : ∀ o i, Km o i ≠ 0 → ∃ v, Pv v (headOfW a hwi i) ∧ Pv v (lastOfW f a ls hwo o))
    (hsep : ∀ (j : Fin (s a)) v v' t t', Pv v t → Pv v' t' → tup₀ a t j = tup₀ a t' j → v = v')
    (adm : List (Fin sd) → List (Fin sd) → Prop)
    (hadm : ∀ ys xs, adm ys xs → ∃ v t₀ t₁, Pv v t₀ ∧ Pv v t₁ ∧ crdAt crd xs 0 = tup₀ a t₀ J0 ∧
      crdAt crd xs 1 = tup₀ a t₁ J1) :
    KeyedOn (· = 1) (blockPos crd (2 * ls.length)) (fun o i => Km o i)
      (fun o => toListS s wo (tupCoordsQ s gr₀ tup₀ crd wo o))
      (fun i => toListS s wi (tupCoordsQ s gr₀ tup₀ crd wi i)) adm := by
  have hio := block_io₀ s tup₀ f a hsa Acts Srow Scol hA Pv ls hwo hwi Km hmo hao hmi hai hR hC hiR hiC hent
  subst hwo hwi
  replace hio : ∀ o i, Km o i ≠ 0 → tup₀ a (lastIdx f a ls o) = tup₀ a i.1 := hio
  have h0 : 0 < s a := by omega
  have h1 : 1 < s a := by omega
  have hsO0 : ∀ o, crdAt crd (SOf o) (2 * ls.length) = tup₀ a (lastIdx f a ls o) J0 := fun o => by
    have e := crdAt_lines_last s crd gr₀ tup₀ f a hsf ls o 0 h0
    rwa [Nat.add_zero] at e
  have hsO1 : ∀ o, crdAt crd (SOf o) (2 * ls.length + 1) = tup₀ a (lastIdx f a ls o) J1 := fun o =>
    crdAt_lines_last s crd gr₀ tup₀ f a hsf ls o 1 h1
  have hsI : ∀ (i : WordIdx dim₀ [a]) (j : ℕ) (hj : j < s a),
      crdAt crd (toListS s [a] (tupCoordsQ s gr₀ tup₀ crd [a] i)) j = tup₀ a i.1 ⟨j, hj⟩ :=
    crdAt_single s crd gr₀ tup₀ a
  have hne01 : (J0 : Fin (s a)) ≠ J1 := fun h => absurd (congrArg Fin.val h) (by norm_num)
  refine ⟨fun ys xs hadmx h => ?_, fun o i o' i' he he' hk => ?_⟩
  · obtain ⟨v₀, t₀, t₁, hP₀, hP₁, hx0, hx1⟩ := hadm ys xs hadmx
    obtain ⟨o₁, i₁, he₁, hp₁⟩ := h 0
    obtain ⟨o₂, i₂, he₂, hp₂⟩ := h 1
    rw [blockPos_zero, blockPos_zero, Prod.mk.injEq] at hp₁
    rw [blockPos_one, blockPos_one, Prod.mk.injEq] at hp₂
    obtain ⟨v₁, hi₁, ho₁⟩ := hent o₁ i₁ he₁
    have hlo : (wordShift Acts Scol _ ls.length hmo hao).live o₁ = true := by
      rw [wordShift_lastIdx_live f a Acts Scol hA ls hmo hao o₁]
      exact (hiC v₁).1 _ ho₁
    have hli : (wordShift Acts Scol [a] 0 hmi hai).live i₁ = true := (hiC v₁).1 _ hi₁
    have hc := hC.support he₁ hlo
    have he : Km ((wordShift Acts Scol _ ls.length hmo hao).set o₁ ((Scol a hA).idx t₁))
        ((wordShift Acts Scol [a] 0 hmi hai).set i₁ ((Scol a hA).idx t₁)) ≠ 0 := by
      rw [hC.shift hc.1 hc.2 _ hlo hli]
      exact he₁
    refine ⟨_, _, he, fun j => ?_⟩
    obtain ⟨v', hi', -⟩ := hent _ _ he
    have hs0 : tup₀ a ((Scol a hA).set i₁.1 ((Scol a hA).idx t₁)) J0 = tup₀ a i₁.1 J0 := hkC _ _ _ hne01
    have e0 : tup₀ a ((Scol a hA).set i₁.1 ((Scol a hA).idx t₁)) J0 = tup₀ a t₀ J0 := by
      rw [hs0, ← hsI i₁ 0 h0, hp₁.2, hx0]
    obtain rfl : v' = v₀ := hsep _ _ _ _ _ hi' hP₀ e0
    have hidx : (Scol a hA).idx ((Scol a hA).set i₁.1 ((Scol a hA).idx t₁)) = (Scol a hA).idx t₁ :=
      (Scol a hA).idx_set _ _ hli
    have e1 : tup₀ a ((Scol a hA).set i₁.1 ((Scol a hA).idx t₁)) J1 = tup₀ a t₁ J1 := (hiC v').2 _ _ hi' hP₁ hidx
    have hio' := hio _ _ he
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hj with rfl | rfl
    · rw [blockPos_zero, blockPos_zero]
      refine Prod.ext ?_ ?_
      · show crdAt crd (SOf _) (2 * ls.length) = crdAt crd ys (2 * ls.length)
        rw [hsO0, hio']
        show tup₀ a ((Scol a hA).set i₁.1 ((Scol a hA).idx t₁)) J0 = _
        rw [hs0, ← hp₁.1, hsO0, hio o₁ i₁ he₁]
      · show crdAt crd (toListS s [a] (tupCoordsQ s gr₀ tup₀ crd [a] _)) 0 = crdAt crd xs 0
        rw [hsI _ 0 h0]
        show tup₀ a ((Scol a hA).set i₁.1 ((Scol a hA).idx t₁)) J0 = _
        rw [e0, hx0]
    · rw [blockPos_one, blockPos_one]
      refine Prod.ext ?_ ?_
      · show crdAt crd (SOf _) (2 * ls.length + 1) = crdAt crd ys (2 * ls.length + 1)
        rw [hsO1, hio']
        show tup₀ a ((Scol a hA).set i₁.1 ((Scol a hA).idx t₁)) J1 = _
        rw [e1, ← hx1, ← hp₂.2, ← hp₂.1, hsO1, hio o₂ i₂ he₂, hsI i₂ 1 h1]
      · show crdAt crd (toListS s [a] (tupCoordsQ s gr₀ tup₀ crd [a] _)) 1 = crdAt crd xs 1
        rw [hsI _ 1 h1]
        show tup₀ a ((Scol a hA).set i₁.1 ((Scol a hA).idx t₁)) J1 = _
        rw [e1, hx1]
  · have hk1 := hk 1 rfl
    rw [blockPos_one, blockPos_one, Prod.mk.injEq] at hk1
    have hT1 : tup₀ a i.1 J1 = tup₀ a i'.1 J1 := by rw [← hsI i 1 h1, ← hsI i' 1 h1, hk1.2]
    obtain ⟨v, hi, ho⟩ := hent o i he
    obtain ⟨v', hi'', -⟩ := hent o' i' he'
    have hlo : (wordShift Acts Srow _ ls.length hmo hao).live o = true := by
      rw [wordShift_lastIdx_live f a Acts Srow hA ls hmo hao o]
      exact (hiR v).1 _ ho
    have hli : (wordShift Acts Srow [a] 0 hmi hai).live i = true := (hiR v).1 _ hi
    have hr := hR.support he hlo
    refine ⟨_, _, hR.shift hr.1 hr.2 ((Srow a hA).idx i'.1) hlo hli, fun j => ?_⟩
    have he'' : Km ((wordShift Acts Srow _ ls.length hmo hao).set o ((Srow a hA).idx i'.1))
        ((wordShift Acts Srow [a] 0 hmi hai).set i ((Srow a hA).idx i'.1)) ≠ 0 := by
      rw [hR.shift hr.1 hr.2 _ hlo hli]
      exact he
    obtain ⟨v'', hiv, -⟩ := hent _ _ he''
    have hs1 : tup₀ a ((Srow a hA).set i.1 ((Srow a hA).idx i'.1)) J1 = tup₀ a i'.1 J1 :=
      (hkR _ _ _ (Ne.symm hne01)).trans hT1
    obtain rfl : v'' = v' := hsep _ _ _ _ _ hiv hi'' hs1
    have hidx : (Srow a hA).idx ((Srow a hA).set i.1 ((Srow a hA).idx i'.1)) = (Srow a hA).idx i'.1 :=
      (Srow a hA).idx_set _ _ hli
    have hs0 : tup₀ a ((Srow a hA).set i.1 ((Srow a hA).idx i'.1)) J0 = tup₀ a i'.1 J0 :=
      (hiR v'').2 _ _ hiv hi'' hidx
    have hT : tup₀ a ((Srow a hA).set i.1 ((Srow a hA).idx i'.1)) = tup₀ a i'.1 := by
      funext j'
      rcases (by omega : j'.val = 0 ∨ j'.val = 1) with hj | hj
      · rw [show j' = J0 from Fin.ext hj]
        exact hs0
      · rw [show j' = J1 from Fin.ext hj]
        exact hs1
    have hio'' := (hio _ _ he'').trans hT
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hj with rfl | rfl
    · rw [blockPos_zero, blockPos_zero]
      refine Prod.ext ?_ ?_
      · show crdAt crd (SOf _) (2 * ls.length) = crdAt crd (SOf o') (2 * ls.length)
        rw [hsO0, hsO0, hio'', hio o' i' he']
      · show crdAt crd (toListS s [a] (tupCoordsQ s gr₀ tup₀ crd [a] _)) 0 =
          crdAt crd (toListS s [a] (tupCoordsQ s gr₀ tup₀ crd [a] i')) 0
        rw [hsI _ 0 h0, hsI _ 0 h0]
        show tup₀ a ((Srow a hA).set i.1 ((Srow a hA).idx i'.1)) J0 = _
        rw [hs0]
    · rw [blockPos_one, blockPos_one]
      refine Prod.ext ?_ ?_
      · show crdAt crd (SOf _) (2 * ls.length + 1) = crdAt crd (SOf o') (2 * ls.length + 1)
        rw [hsO1, hsO1, hio'', hio o' i' he']
      · show crdAt crd (toListS s [a] (tupCoordsQ s gr₀ tup₀ crd [a] _)) 1 =
          crdAt crd (toListS s [a] (tupCoordsQ s gr₀ tup₀ crd [a] i')) 1
        rw [hsI _ 1 h1, hsI _ 1 h1]
        show tup₀ a ((Srow a hA).set i.1 ((Srow a hA).idx i'.1)) J1 = _
        rw [hs1]

end BlockKeyed

end SymPlGH.Evaluation.Ordinary.TypedRecord
