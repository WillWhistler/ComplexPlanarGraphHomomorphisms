module

public import SymPlGH.Decision.Compile.Bal.OrdPal.CertRows
public import SymPlGH.Decision.Compile.Bal.EncComplete

/-!
# The literal table of the ordinary branch in row form

Section 43 (a list of words `T_a` and one arbitrary column `r_a` per entry, with `v = Σ_a B_{v,a} r_a`
required for each of the listed columns `v` on a word `T`; the rows on the replica with sole self-dual carrier
`A`, encoding `A` identically and `X` isometrically in `A A`, with the scalar initial algebra and all three
column tests on the literal words) and Theorem 45.2, completeness direction.

The declared slots of the ordinary branch (`ordDecl`) are the palette of the code as literal slots (`palSlots`), the
encoded primitive states of the palette entries (`encSlots`: `J` on every letter `X`, the identity on every letter
`A`, applied to the primitive state), the encoding `J : X → A A`, the scalar `κ⁻¹ = 1` and the projection `J J^†`.
At any shape whose first slots are these, the identities (I1)–(I3) of the branch hold when `J^† J = 1`
(`idOK_jIsoId`, `idOK_projId`, `idOK_encId`), with the size identities of the declared slots (`idOK_declSizes`).

A literal table (`OrdLitTable`) lists the leaves (their numbers of letters `A` and literal entries) and, for every
row (`ORow`: the empty state, the join of two leaves, the bend of a leaf at the cup of `A`, the encoded primitive
state of a palette entry, the self-pairing of `X` bent through the carrier), one leaf and a coefficient whose
product with the leaf is the row. At a shape holding
the declared slots, the leaves and the coefficients, every row identity `lhs = B u` holds (`idOK_row`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OrdPal

variable (pf : PeriodFn)

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Compile RowsTok

/-! ### Literal slots -/

/-- **The values of literal entries** at the described numbers `L`, in the box of `r` rows and `c` columns. -/
def litVal (L : List ℝ) (r c : ℕ) (lit : List (List NumC)) : FM :=
  fun i j => if i < r ∧ j < c then NumC.val (envOf L) (Shape.lnum lit i j) else 0

/-- The literal value matrix is boxed at `r × c`. -/
theorem boxed_litVal (L : List ℝ) (r c : ℕ) (lit : List (List NumC)) : Boxed r c (litVal L r c lit) :=
  fun i j h => by simp only [litVal, h, ↓reduceIte]

/-- **A literal slot**: literal entries with their values at `L`. -/
def litSlot (L : List ℝ) (r c : ℕ) (lit : List (List NumC)) : DSlot := (r, c, some lit, litVal L r c lit)

/-- A literal slot whose entries are well defined has literal entries. -/
theorem litsAt_litSlot {L : List ℝ} {r c : ℕ} {lit : List (List NumC)}
    (hg : ∀ i < r, ∀ j < c, NumC.Good (envOf L) (Shape.lnum lit i j)) : (litSlot L r c lit).LitsAt L := by
  intro lit' h i hi j hj
  simp only [litSlot, Option.some.injEq] at h
  subst h
  refine ⟨hg i hi j hj, ?_⟩
  have hi' : i < r := hi
  have hj' : j < c := hj
  simp [litSlot, litVal, hi', hj']

/-! ### The declared slots -/

/-- The number of palette entries of a code. -/
abbrev npAt (c : SheetCode) : ℕ := 2 * (ordLAt pf c + 8)

/-- `npAt` at the period of the procedure. -/
abbrev np := @npAt codePeriod

/-- The word of the palette entry `k` in the two sorts. -/
abbrev palW (k : ℕ) : SymPlGH.Decision.Spaces.Word (Bool ⊕ Empty) := SymPlGH.Decision.Diagram.wT sortL (palSorts k)

/-- **The palette as declared literal slots.** -/
def palSlotsAt (c : SheetCode) (L : List ℝ) : List DSlot := (ordPalAt pf c).map fun x => litSlot L x.1 x.2.1 x.2.2

/-- `palSlotsAt` at the period of the procedure. -/
abbrev palSlots := @palSlotsAt codePeriod

/-- The value of the palette slot `k` at `L`. -/
def palValAt (c : SheetCode) (L : List ℝ) (k : ℕ) : FM :=
  litVal L (palStateAt pf c k).1 (palStateAt pf c k).2.1 (palStateAt pf c k).2.2

/-- `palValAt` at the period of the procedure. -/
abbrev palVal := @palValAt codePeriod

/-- **The encoded primitive state of the palette entry `k`** (Theorem 43.4): `J` on every letter `X`, the
identity on every letter `A`, applied to the primitive state. -/
def encValAt (c : SheetCode) (L : List ℝ) (J : FM) (k : ℕ) : FM :=
  fmul (SymPlGH.Decision.Diagram.wsize (sz1 (qOfAt pf c)) (carW (palW k)))
    (SymPlGH.Decision.Diagram.wsize (sz2 (qOfAt pf c)) (palW k)) 1 (legJ (qOfAt pf c) J (palW k)) (palValAt pf c L k)

/-- `encValAt` at the period of the procedure. -/
abbrev encVal := @encValAt codePeriod

/-- The slots of the encoded primitive states. -/
def encSlotsAt (c : SheetCode) (L : List ℝ) (J : FM) : List DSlot :=
  (List.range (npAt pf c)).map fun k =>
    (SymPlGH.Decision.Diagram.wsize (sz1 (qOfAt pf c)) (carW (palW k)), 1, none, encValAt pf c L J k)

/-- `encSlotsAt` at the period of the procedure. -/
abbrev encSlots := @encSlotsAt codePeriod

/-- The slots of `J`, of `κ⁻¹ = 1` and of `J J^†`. -/
def jSlotsAt (c : SheetCode) (J : FM) : List DSlot :=
  [(qOfAt pf c * qOfAt pf c, qOfAt pf c, none, J), (1, 1, none, fid 1),
    (qOfAt pf c * qOfAt pf c, qOfAt pf c * qOfAt pf c, none,
      fmul (qOfAt pf c * qOfAt pf c) (qOfAt pf c) (qOfAt pf c * qOfAt pf c) J (fadj (qOfAt pf c * qOfAt pf c) (qOfAt pf c) J))]

/-- `jSlotsAt` at the period of the procedure. -/
abbrev jSlots := @jSlotsAt codePeriod

/-- **The declared slots of the ordinary branch**: the palette, the encoded primitive states, `J`, `κ⁻¹` and
`J J^†`. -/
def ordDeclAt (c : SheetCode) (L : List ℝ) (J : FM) : List DSlot := palSlotsAt pf c L ++ encSlotsAt pf c L J ++ jSlotsAt pf c J

/-- `ordDeclAt` at the period of the procedure. -/
abbrev ordDecl := @ordDeclAt codePeriod

/-- There is one palette slot per palette entry. -/
theorem length_palSlotsAt (c : SheetCode) (L : List ℝ) : (palSlotsAt pf c L).length = npAt pf c := by
  simp [palSlotsAt, ordPalAt]

/-- There is one encoding slot per palette entry. -/
theorem length_encSlotsAt (c : SheetCode) (L : List ℝ) (J : FM) : (encSlotsAt pf c L J).length = npAt pf c := by
  simp [encSlotsAt]

/-- The ordinary declarations have `2 np c + 3` slots. -/
theorem length_ordDeclAt (c : SheetCode) (L : List ℝ) (J : FM) : (ordDeclAt pf c L J).length = 2 * npAt pf c + 3 := by
  simp [ordDeclAt, length_palSlotsAt, length_encSlotsAt, jSlotsAt]
  omega

/-- `length_ordDeclAt` at the period of the procedure. -/
theorem length_ordDecl (c : SheetCode) (L : List ℝ) (J : FM) : (ordDecl c L J).length = 2 * np c + 3 :=
  length_ordDeclAt codePeriod (c := c) (L := L) (J := J)

/-! ### Slots of a concatenation -/

/-- Slots placed as a concatenation give the first part placed at the same position. -/
theorem _root_.SymPlGH.Decision.Compile.Bal.Shape.SlotsAt.left {s : Shape} {A : ℕ → FM} {r : ℕ}
    {ds₁ ds₂ : List DSlot} (h : s.SlotsAt A r (ds₁ ++ ds₂)) : s.SlotsAt A r ds₁ := fun j hj => by
  have := h j (by simp; omega)
  rwa [List.getElem_append_left hj] at this

/-- Slots placed as a concatenation give the second part placed after the first. -/
theorem _root_.SymPlGH.Decision.Compile.Bal.Shape.SlotsAt.right {s : Shape} {A : ℕ → FM} {r : ℕ}
    {ds₁ ds₂ : List DSlot} (h : s.SlotsAt A r (ds₁ ++ ds₂)) : s.SlotsAt A (r + ds₁.length) ds₂ := fun j hj => by
  have := h (ds₁.length + j) (by simp; omega)
  rw [List.getElem_append_right (by omega)] at this
  simpa [Nat.add_assoc] using this

/-! ### The identities of the declared slots -/

section Decl

variable {c : SheetCode} {L : List ℝ} {J : FM} {S : Shape} {A : ℕ → FM}

/-- The encoding isometry slots are stored at their index. -/
theorem slotsAt_jSlotsAt (h : S.SlotsAt A 0 (ordDeclAt pf c L J)) : S.SlotsAt A (jSlotAt pf c) (jSlotsAt pf c J) := by
  have h' := h.right (ds₁ := palSlotsAt pf c L ++ encSlotsAt pf c L J)
  rw [List.length_append, length_palSlotsAt, length_encSlotsAt, Nat.zero_add,
    show npAt pf c + npAt pf c = jSlotAt pf c by unfold jSlotAt npAt; ring] at h'
  exact h'

/-- The encoding isometry slot has size `q² × q` and holds `J`. -/
theorem jSlot_sizesAt (h : S.SlotsAt A 0 (ordDeclAt pf c L J)) (hJ : Boxed (qOfAt pf c * qOfAt pf c) (qOfAt pf c) J) :
    S.rows (jSlotAt pf c) = qOfAt pf c * qOfAt pf c ∧ S.cols (jSlotAt pf c) = qOfAt pf c ∧ S.mat A (jSlotAt pf c) = J := by
  have hj := slotsAt_jSlotsAt pf h
  have h0 : 0 < (jSlotsAt pf c J).length := by simp [jSlotsAt]
  refine ⟨?_, ?_, ?_⟩
  · simpa [jSlotsAt] using hj.rows h0
  · simpa [jSlotsAt] using hj.cols h0
  · simpa [jSlotsAt] using hj.mat h0 (by simpa [jSlotsAt] using hJ)

/-- The scalar slot has size `1 × 1` and holds the identity. -/
theorem kSlot_sizesAt (h : S.SlotsAt A 0 (ordDeclAt pf c L J)) :
    S.rows (kSlotAt pf c) = 1 ∧ S.cols (kSlotAt pf c) = 1 ∧ S.mat A (kSlotAt pf c) = fid 1 := by
  have hj := slotsAt_jSlotsAt pf h
  have h1 : 1 < (jSlotsAt pf c J).length := by simp [jSlotsAt]
  refine ⟨?_, ?_, ?_⟩
  · simpa [jSlotsAt, jSlotAt, kSlotAt] using hj.rows h1
  · simpa [jSlotsAt, jSlotAt, kSlotAt] using hj.cols h1
  · simpa [jSlotsAt, jSlotAt, kSlotAt] using hj.mat h1 (by simpa [jSlotsAt] using boxed_fid 1)

/-- The projection slot of the ordinary declarations is `q² × q²` and holds its listed product. -/
theorem pSlot_sizesAt (h : S.SlotsAt A 0 (ordDeclAt pf c L J)) :
    S.rows (pSlotAt pf c) = qOfAt pf c * qOfAt pf c ∧ S.cols (pSlotAt pf c) = qOfAt pf c * qOfAt pf c ∧
      S.mat A (pSlotAt pf c) = fmul (qOfAt pf c * qOfAt pf c) (qOfAt pf c) (qOfAt pf c * qOfAt pf c) J (fadj (qOfAt pf c * qOfAt pf c) (qOfAt pf c) J) := by
  have hj := slotsAt_jSlotsAt pf h
  have h2 : 2 < (jSlotsAt pf c J).length := by simp [jSlotsAt]
  refine ⟨?_, ?_, ?_⟩
  · simpa [jSlotsAt, jSlotAt, pSlotAt] using hj.rows h2
  · simpa [jSlotsAt, jSlotAt, pSlotAt] using hj.cols h2
  · simpa [jSlotsAt, jSlotAt, pSlotAt] using hj.mat h2 (by simpa [jSlotsAt] using boxed_fmul _ _ _ _ _)

/-- **(I1) holds** when `J^† J = 1`. -/
theorem idOK_jIsoIdAt (h : S.SlotsAt A 0 (ordDeclAt pf c L J)) (hJb : Boxed (qOfAt pf c * qOfAt pf c) (qOfAt pf c) J)
    (hJ : fmul (qOfAt pf c) (qOfAt pf c * qOfAt pf c) (qOfAt pf c) (fadj (qOfAt pf c * qOfAt pf c) (qOfAt pf c) J) J = fid (qOfAt pf c)) :
    S.IdOK A (jIsoId (qOfAt pf c) (jSlotAt pf c)) := by
  obtain ⟨hjr, hjc, hjm⟩ := jSlot_sizesAt pf h hJb
  obtain ⟨hkr, hkc, hkm⟩ := kSlot_sizesAt pf h
  have Ek : Ev (S.mat A) S.rows S.cols [(0, jSlotAt pf c + 1, 0)] (1, 1, fid 1) := by
    have := ev_mat (mat := S.mat A) (rows := S.rows) (cols := S.cols) (jSlotAt pf c + 1) 0
    rw [show jSlotAt pf c + 1 = kSlotAt pf c from rfl, hkr, hkc, hkm] at this
    exact this
  have Ej : Ev (S.mat A) S.rows S.cols [(0, jSlotAt pf c, 0)] (qOfAt pf c * qOfAt pf c, qOfAt pf c, J) := by
    have := ev_mat (mat := S.mat A) (rows := S.rows) (cols := S.cols) (jSlotAt pf c) 0
    rwa [hjr, hjc, hjm] at this
  have E := ev_kron Ek (ev_mul (ev_adj Ej 0 0) Ej 0 0) 0 0
  refine Shape.idOK_of_ev (r := qOfAt pf c) (c := qOfAt pf c) (ev_sizes E (Nat.one_mul _) (Nat.one_mul _)) (ev_id _ 0) ?_
  rw [hJ, fkron_one_left (boxed_fid _)]

/-- **(I3) holds**: the slot of `J J^†` is `κ⁻¹ ⊗ (J J^†)` at `κ⁻¹ = 1`. -/
theorem idOK_projIdAt (h : S.SlotsAt A 0 (ordDeclAt pf c L J)) (hJb : Boxed (qOfAt pf c * qOfAt pf c) (qOfAt pf c) J) :
    S.IdOK A (projId (jSlotAt pf c)) := by
  obtain ⟨hjr, hjc, hjm⟩ := jSlot_sizesAt pf h hJb
  obtain ⟨hkr, hkc, hkm⟩ := kSlot_sizesAt pf h
  obtain ⟨hpr, hpc, hpm⟩ := pSlot_sizesAt pf h
  have Ek : Ev (S.mat A) S.rows S.cols [(0, jSlotAt pf c + 1, 0)] (1, 1, fid 1) := by
    have := ev_mat (mat := S.mat A) (rows := S.rows) (cols := S.cols) (jSlotAt pf c + 1) 0
    rw [show jSlotAt pf c + 1 = kSlotAt pf c from rfl, hkr, hkc, hkm] at this
    exact this
  have Ej : Ev (S.mat A) S.rows S.cols [(0, jSlotAt pf c, 0)] (qOfAt pf c * qOfAt pf c, qOfAt pf c, J) := by
    have := ev_mat (mat := S.mat A) (rows := S.rows) (cols := S.cols) (jSlotAt pf c) 0
    rwa [hjr, hjc, hjm] at this
  have Ep : Ev (S.mat A) S.rows S.cols [(0, jSlotAt pf c + 2, 0)] (qOfAt pf c * qOfAt pf c, qOfAt pf c * qOfAt pf c,
      fmul (qOfAt pf c * qOfAt pf c) (qOfAt pf c) (qOfAt pf c * qOfAt pf c) J (fadj (qOfAt pf c * qOfAt pf c) (qOfAt pf c) J)) := by
    have := ev_mat (mat := S.mat A) (rows := S.rows) (cols := S.cols) (jSlotAt pf c + 2) 0
    rw [show jSlotAt pf c + 2 = pSlotAt pf c from rfl, hpr, hpc, hpm] at this
    exact this
  have E := ev_kron Ek (ev_mul Ej (ev_adj Ej 0 0) 0 0) 0 0
  refine Shape.idOK_of_ev Ep (ev_sizes E (Nat.one_mul _) (Nat.one_mul _)) ?_
  rw [fkron_one_left (boxed_fmul _ _ _ _ _)]

/-- The palette slots are stored at the start. -/
theorem slotsAt_palSlotsAt (h : S.SlotsAt A 0 (ordDeclAt pf c L J)) : S.SlotsAt A 0 (palSlotsAt pf c L) :=
  (h.left (ds₁ := palSlotsAt pf c L ++ encSlotsAt pf c L J)).left

/-- The encoding slots are stored after the palette slots. -/
theorem slotsAt_encSlotsAt (h : S.SlotsAt A 0 (ordDeclAt pf c L J)) : S.SlotsAt A (npAt pf c) (encSlotsAt pf c L J) := by
  have h' := (h.left (ds₁ := palSlotsAt pf c L ++ encSlotsAt pf c L J)).right
  rwa [length_palSlotsAt, Nat.zero_add] at h'

/-- Palette slot `k` is the literal slot of palette state `k`. -/
theorem getElem_palSlotsAt {k : ℕ} (hk : k < (palSlotsAt pf c L).length) :
    (palSlotsAt pf c L)[k] = litSlot L (palStateAt pf c k).1 (palStateAt pf c k).2.1 (palStateAt pf c k).2.2 := by
  simp [palSlotsAt, ordPalAt]

/-- Encoding slot `k` holds the encoded palette value with the size of its carrier word. -/
theorem getElem_encSlotsAt {k : ℕ} (hk : k < (encSlotsAt pf c L J).length) :
    (encSlotsAt pf c L J)[k] = (SymPlGH.Decision.Diagram.wsize (sz1 (qOfAt pf c)) (carW (palW k)), 1, none, encValAt pf c L J k) := by
  simp [encSlotsAt]

/-- The `k`-th palette slot of the ordinary declarations is a column holding the palette value. -/
theorem palSlot_sizesAt (h : S.SlotsAt A 0 (ordDeclAt pf c L J)) {k : ℕ} (hk : k < npAt pf c) :
    S.rows k = (palStateAt pf c k).1 ∧ S.cols k = 1 ∧ S.mat A k = palValAt pf c L k := by
  have hp := slotsAt_palSlotsAt pf h
  have hk' : k < (palSlotsAt pf c L).length := by rw [length_palSlotsAt]; exact hk
  have e := getElem_palSlotsAt pf (L := L) hk'
  have hr := hp.rows hk'
  have hc := hp.cols hk'
  have hm := hp.mat hk' (by rw [e]; exact boxed_litVal _ _ _ _)
  rw [Nat.zero_add, e] at hr hc hm
  exact ⟨hr, hc, hm⟩

/-- The word of a sort list has size `q^n` in the two-sort sizes, with `n` its length. -/
theorem wsize_sz2_wT (q : ℕ) : ∀ ss : List Bool,
    SymPlGH.Decision.Diagram.wsize (sz2 q) (SymPlGH.Decision.Diagram.wT sortL ss) = q ^ ss.length
  | [] => rfl
  | b :: ss => by
    simp only [SymPlGH.Decision.Diagram.wT, SymPlGH.Decision.Diagram.wsize, wsize_sz2_wT q ss,
      List.length_cons, pow_succ']

/-- The size of the word of palette entry `k` is the number of rows of its state. -/
theorem palSorts_sizeAt (c : SheetCode) (k : ℕ) :
    SymPlGH.Decision.Diagram.wsize (sz2 (qOfAt pf c)) (palW k) = (palStateAt pf c k).1 := by
  rw [wsize_sz2_wT, palSorts_length, qOfAt, ← pow_mul]
  rfl

/-- Encoding slot `k` has the size of its carrier word, one column and holds the encoded palette
    value. -/
theorem encSlot_sizesAt (h : S.SlotsAt A 0 (ordDeclAt pf c L J)) {k : ℕ} (hk : k < npAt pf c) :
    S.rows (encSlotAt pf c k) = SymPlGH.Decision.Diagram.wsize (sz1 (qOfAt pf c)) (carW (palW k)) ∧
      S.cols (encSlotAt pf c k) = 1 ∧ S.mat A (encSlotAt pf c k) = encValAt pf c L J k := by
  have hp := slotsAt_encSlotsAt pf h
  have hk' : k < (encSlotsAt pf c L J).length := by rw [length_encSlotsAt]; exact hk
  have e := getElem_encSlotsAt pf (J := J) (L := L) hk'
  have hr := hp.rows hk'
  have hc := hp.cols hk'
  have hm := hp.mat hk' (by rw [e]; exact boxed_fmul _ _ _ _ _)
  rw [e] at hr hc hm
  exact ⟨hr, hc, hm⟩

/-- **(I2) holds**: the encoded primitive state of the palette entry `k` is `J` on its letters `X`. -/
theorem idOK_encIdAt (h : S.SlotsAt A 0 (ordDeclAt pf c L J)) (hJb : Boxed (qOfAt pf c * qOfAt pf c) (qOfAt pf c) J) {k : ℕ}
    (hk : k < npAt pf c) : S.IdOK A (encId (qOfAt pf c) (jSlotAt pf c) (encSlotAt pf c k) k) := by
  obtain ⟨hjr, hjc, hjm⟩ := jSlot_sizesAt pf h hJb
  obtain ⟨hpr, hpc, hpm⟩ := palSlot_sizesAt pf h hk
  obtain ⟨her, hec, hem⟩ := encSlot_sizesAt pf h hk
  have Ep : Ev (S.mat A) S.rows S.cols [(0, k, 0)]
      (SymPlGH.Decision.Diagram.wsize (sz2 (qOfAt pf c)) (palW k), 1, palValAt pf c L k) := by
    have := ev_mat (mat := S.mat A) (rows := S.rows) (cols := S.cols) k 0
    rwa [hpr, hpc, hpm, ← palSorts_sizeAt] at this
  have E := ev_mul (ev_legTok (A := A) hjr hjc (palSorts k)) Ep 0 0
  have Ee : Ev (S.mat A) S.rows S.cols [(0, encSlotAt pf c k, 0)]
      (SymPlGH.Decision.Diagram.wsize (sz1 (qOfAt pf c)) (carW (palW k)), 1, encValAt pf c L J k) := by
    have := ev_mat (mat := S.mat A) (rows := S.rows) (cols := S.cols) (encSlotAt pf c k) 0
    rwa [her, hec, hem] at this
  refine Shape.idOK_of_ev Ee (ev_congr E ?_) rfl
  rw [hjm]
  rfl

/-- The carrier of the word of a sort list has size `q` to the length of its encoded code list. -/
theorem wsize_carW_wT (q : ℕ) : ∀ ss : List Bool,
    SymPlGH.Decision.Diagram.wsize (sz1 q) (carW (SymPlGH.Decision.Diagram.wT sortL ss)) =
      q ^ (encCodes 0 ss).length
  | [] => rfl
  | false :: ss => by
    simp only [SymPlGH.Decision.Diagram.wT, carW, SymPlGH.Decision.Diagram.wsize, wsize_carW_wT q ss, encCodes,
      List.flatMap_cons, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append, List.length_cons,
      pow_succ']
  | true :: ss => by
    simp only [SymPlGH.Decision.Diagram.wT, carW, SymPlGH.Decision.Diagram.wsize, wsize_carW_wT q ss, encCodes,
      List.flatMap_cons, ↓reduceIte, List.cons_append, List.nil_append, List.length_cons]
    ring

/-- **The size identities of the declared slots hold.** -/
theorem idOK_declSizesAt (h : S.SlotsAt A 0 (ordDeclAt pf c L J)) (hJb : Boxed (qOfAt pf c * qOfAt pf c) (qOfAt pf c) J) :
    S.IdOK A (sizeId (jSlotAt pf c) (qOfAt pf c * qOfAt pf c) (qOfAt pf c)) ∧ S.IdOK A (sizeId (kSlotAt pf c) 1 1) ∧
      S.IdOK A (sizeId (pSlotAt pf c) (qOfAt pf c * qOfAt pf c) (qOfAt pf c * qOfAt pf c)) ∧
      ∀ k < npAt pf c, S.IdOK A (sizeId (encSlotAt pf c k) (qOfAt pf c ^ (encCodes 0 (palSorts k)).length) 1) := by
  obtain ⟨hjr, hjc, -⟩ := jSlot_sizesAt pf h hJb
  obtain ⟨hkr, hkc, -⟩ := kSlot_sizesAt pf h
  obtain ⟨hpr, hpc, -⟩ := pSlot_sizesAt pf h
  refine ⟨Shape.idOK_sizeId hjr hjc, Shape.idOK_sizeId hkr hkc, Shape.idOK_sizeId hpr hpc, fun k hk => ?_⟩
  obtain ⟨her, hec, -⟩ := encSlot_sizesAt pf h hk
  exact Shape.idOK_sizeId (her.trans (wsize_carW_wT _ _)) hec

end Decl

/-! ### The literal table -/

/-- **The rows of an ordinary table** (Section 43): the empty state, the join of two leaves, the bend of a leaf at
the cup of `A`, the encoded primitive state of a palette entry, and the self-pairing of `X` bent through the
carrier. -/
inductive ORow
  | empty
  | join (a b : ℕ)
  | bend (a : ℕ)
  | pal (k : ℕ)
  | capX
  deriving DecidableEq

/-- The rows over `nl` leaves, the palette of the code and the self-pairing of `X`. -/
def oRowsAt (c : SheetCode) (nl : ℕ) : List ORow :=
  ORow.empty :: ((List.range nl).flatMap fun a => (List.range nl).map (ORow.join a)) ++
    (List.range nl).map ORow.bend ++ (List.range (npAt pf c)).map ORow.pal ++ [ORow.capX]

/-- `oRowsAt` at the period of the procedure. -/
abbrev oRows := @oRowsAt codePeriod

/-- The value of a leaf with literal entries `lit` on a word of `n` letters `A`. -/
def leafValAt (c : SheetCode) (L : List ℝ) (n : ℕ) (lit : List (List NumC)) : FM := litVal L (qOfAt pf c ^ n) 1 lit

/-- `leafValAt` at the period of the procedure. -/
abbrev leafVal := @leafValAt codePeriod

/-- The number of letters `A` of the word of a row, for leaves of `len a` letters. -/
def rowLen (len : ℕ → ℕ) : ORow → ℕ
  | .empty => 0
  | .join a b => len a + len b
  | .bend a => len a + 2
  | .pal k => (encCodes 0 (palSorts k)).length
  | .capX => 4

/-- **The value of a row**: the empty state, the tensor product of two leaves, `(1 ⊗ u_a ⊗ 1)` applied to the
cup of `A` (palette entry `12`), the encoded primitive state of a palette entry, and the value of `capXLhs` at the
declared slots, `(1 ⊗ w^†) cup_4` for the encoded cup `w` of `X`. -/
def rowValAt (c : SheetCode) (L : List ℝ) (J : FM) (len : ℕ → ℕ) (u : ℕ → FM) : ORow → FM
  | .empty => fid 1
  | .join a b => fkron (qOfAt pf c ^ len a) 1 (qOfAt pf c ^ len b) 1 (u a) (u b)
  | .bend a => fmul (qOfAt pf c * qOfAt pf c ^ len a * qOfAt pf c) (qOfAt pf c * 1 * qOfAt pf c) 1
      (fkron (qOfAt pf c * qOfAt pf c ^ len a) (qOfAt pf c * 1) (qOfAt pf c) (qOfAt pf c)
        (fkron (qOfAt pf c) (qOfAt pf c) (qOfAt pf c ^ len a) 1 (fid (qOfAt pf c)) (u a)) (fid (qOfAt pf c))) (palValAt pf c L 12)
  | .pal k => encValAt pf c L J k
  | .capX => capXRow (qOfAt pf c) (palValAt pf c L 12) (encValAt pf c L J 14)

/-- `rowValAt` at the period of the procedure. -/
abbrev rowVal := @rowValAt codePeriod

/-- **The value of the palette leaf `k`** (for Theorem 43.9): the encoded primitive state of the palette entry
`k < np c`, the self-pairing of `X` bent through the carrier at `np c` (the value of the row `capX`), zero above. -/
def leafPrimAt (c : SheetCode) (L : List ℝ) (J : FM) (k : ℕ) : FM :=
  if k < npAt pf c then encValAt pf c L J k else if k = npAt pf c then capXRow (qOfAt pf c) (palValAt pf c L 12) (encValAt pf c L J 14) else 0

/-- `leafPrimAt` at the period of the procedure. -/
abbrev leafPrim := @leafPrimAt codePeriod

/-- The number of letters `A` of the palette leaf `k < np c + 1`. -/
def leafLenAt (c : SheetCode) (k : ℕ) : ℕ := if k < npAt pf c then (encCodes 0 (palSorts k)).length else 4

/-- `leafLenAt` at the period of the procedure. -/
abbrev leafLen := @leafLenAt codePeriod

/-- Below `np c`, the leaf primitive is the encoded palette value. -/
theorem leafPrim_ltAt {c : SheetCode} {L : List ℝ} {J : FM} {k : ℕ} (hk : k < npAt pf c) :
    leafPrimAt pf c L J k = encValAt pf c L J k := ite_eq_left hk

/-- At `np c`, the leaf primitive is the cap row. -/
theorem leafPrim_npAt (c : SheetCode) (L : List ℝ) (J : FM) :
    leafPrimAt pf c L J (npAt pf c) = capXRow (qOfAt pf c) (palValAt pf c L 12) (encValAt pf c L J 14) := by
  simp [leafPrimAt]

/-- Below `np c`, the leaf length is the length of the encoded sort list. -/
theorem leafLen_ltAt {c : SheetCode} {k : ℕ} (hk : k < npAt pf c) : leafLenAt pf c k = (encCodes 0 (palSorts k)).length :=
  ite_eq_left hk

/-- At `np c`, the leaf length is four. -/
theorem leafLen_npAt (c : SheetCode) : leafLenAt pf c (npAt pf c) = 4 := by simp [leafLenAt]

/-- **The literal table of the ordinary branch** (Theorem 43.4): the encoding `J` of `X` in `A A` with
`J^† J = 1`, the leaves (their numbers of letters `A` and literal entries, good at `L`), and for every row a leaf
and a coefficient of the sizes of the two words whose product with the leaf is the row (the row tests). -/
structure OrdLitTableAt (c : SheetCode) (L : List ℝ) where
  J : FM
  nl : ℕ
  len : ℕ → ℕ
  lit : ℕ → List (List NumC)
  leaf : ORow → ℕ
  coef : ORow → FM
  J_boxed : Boxed (qOfAt pf c * qOfAt pf c) (qOfAt pf c) J
  J_iso : fmul (qOfAt pf c) (qOfAt pf c * qOfAt pf c) (qOfAt pf c) (fadj (qOfAt pf c * qOfAt pf c) (qOfAt pf c) J) J = fid (qOfAt pf c)
  lit_good : ∀ a < nl, ∀ i < qOfAt pf c ^ len a, ∀ j < 1, NumC.Good (envOf L) (Shape.lnum (lit a) i j)
  leaf_lt : ∀ r ∈ oRowsAt pf c nl, leaf r < nl
  coef_boxed : ∀ r ∈ oRowsAt pf c nl, Boxed (qOfAt pf c ^ rowLen len r) (qOfAt pf c ^ len (leaf r)) (coef r)
  row_eq : ∀ r ∈ oRowsAt pf c nl, rowValAt pf c L J len (fun a => leafValAt pf c L (len a) (lit a)) r =
    fmul (qOfAt pf c ^ rowLen len r) (qOfAt pf c ^ len (leaf r)) 1 (coef r) (leafValAt pf c L (len (leaf r)) (lit (leaf r)))

/-- `OrdLitTableAt` at the period of the procedure. -/
abbrev OrdLitTable := @OrdLitTableAt codePeriod

/-- The left side of a row, with the leaves at the slots `us`. -/
def rowLhsAt (c : SheetCode) (us : ℕ → ℕ) : ORow → List MTok
  | .empty => [(1, 1, 0)]
  | .join a b => joinLhs (us a) (us b)
  | .bend a => bendLhs (qOfAt pf c) (qOfAt pf c) 12 (us a)
  | .pal k => [(0, encSlotAt pf c k, 0)]
  | .capX => capXLhsAt pf c 12

/-- `rowLhsAt` at the period of the procedure. -/
abbrev rowLhs := @rowLhsAt codePeriod

/-- Palette state `12` has `q²` rows. -/
theorem palState_twelveAt (c : SheetCode) : (palStateAt pf c 12).1 = qOfAt pf c * qOfAt pf c := by
  simp only [palStateAt, qOfAt, lenI, srcB, tgtLen]
  norm_num
  ring

/-- A join row of the layout joins two leaves below `nl`. -/
theorem mem_oRows_joinAt {c : SheetCode} {nl a b : ℕ} (h : ORow.join a b ∈ oRowsAt pf c nl) : a < nl ∧ b < nl := by
  simp only [oRowsAt, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
    List.mem_nil_iff, reduceCtorEq, false_or, or_false] at h
  rcases h with (⟨a', ha, b', hb, e⟩ | ⟨_, _, e⟩) | ⟨_, _, e⟩
  · cases e; exact ⟨ha, hb⟩
  · cases e
  · cases e

/-- `mem_oRows_joinAt` at the period of the procedure. -/
theorem mem_oRows_join {c : SheetCode} {nl a b : ℕ} (h : ORow.join a b ∈ oRows c nl) : a < nl ∧ b < nl :=
  mem_oRows_joinAt codePeriod (c := c) (nl := nl) (a := a) (b := b) (h := h)

/-- A bend row of the layout bends a leaf below `nl`. -/
theorem mem_oRows_bendAt {c : SheetCode} {nl a : ℕ} (h : ORow.bend a ∈ oRowsAt pf c nl) : a < nl := by
  simp only [oRowsAt, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
    List.mem_nil_iff, reduceCtorEq, false_or, or_false] at h
  rcases h with (⟨_, _, _, _, e⟩ | ⟨a', ha, e⟩) | ⟨_, _, e⟩
  · cases e
  · cases e; exact ha
  · cases e

/-- `mem_oRows_bendAt` at the period of the procedure. -/
theorem mem_oRows_bend {c : SheetCode} {nl a : ℕ} (h : ORow.bend a ∈ oRows c nl) : a < nl :=
  mem_oRows_bendAt codePeriod (c := c) (nl := nl) (a := a) (h := h)

/-- A palette row of the layout has index below `np c`. -/
theorem mem_oRows_palAt {c : SheetCode} {nl k : ℕ} (h : ORow.pal k ∈ oRowsAt pf c nl) : k < npAt pf c := by
  simp only [oRowsAt, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
    List.mem_nil_iff, reduceCtorEq, false_or, or_false] at h
  rcases h with (⟨_, _, _, _, e⟩ | ⟨_, _, e⟩) | ⟨k', hk, e⟩
  · cases e
  · cases e
  · cases e; exact hk

/-- The cap row is a row of the layout. -/
theorem capX_mem_oRowsAt (c : SheetCode) (nl : ℕ) : ORow.capX ∈ oRowsAt pf c nl :=
  List.mem_append_right _ (List.mem_singleton_self _)

section Rows

variable {c : SheetCode} {L : List ℝ} {S : Shape} {A : ℕ → FM} (T : OrdLitTableAt pf c L)

/-- **The rows of the literal table hold** (the row tests) at a shape whose first slots are the declared slots, whose
leaf slots `us a` hold the leaves and whose slot `b` holds the coefficient of the row. -/
theorem idOK_rowAt (h : S.SlotsAt A 0 (ordDeclAt pf c L T.J)) {us : ℕ → ℕ}
    (hu : ∀ a < T.nl, S.rows (us a) = qOfAt pf c ^ T.len a ∧ S.cols (us a) = 1 ∧
      S.mat A (us a) = leafValAt pf c L (T.len a) (T.lit a))
    {r : ORow} (hr : r ∈ oRowsAt pf c T.nl) {b : ℕ}
    (hb : S.rows b = qOfAt pf c ^ rowLen T.len r ∧ S.cols b = qOfAt pf c ^ T.len (T.leaf r) ∧ S.mat A b = T.coef r) :
    S.IdOK A (rowLhsAt pf c us r, sumForm [(b, us (T.leaf r))]) := by
  obtain ⟨hbr, hbc, hbm⟩ := hb
  obtain ⟨hur, huc, hum⟩ := hu _ (T.leaf_lt r hr)
  have Ev2 : Ev (S.mat A) S.rows S.cols (sumForm [(b, us (T.leaf r))]) (qOfAt pf c ^ rowLen T.len r, 1,
      fmul (qOfAt pf c ^ rowLen T.len r) (qOfAt pf c ^ T.len (T.leaf r)) 1 (T.coef r)
        (leafValAt pf c L (T.len (T.leaf r)) (T.lit (T.leaf r)))) := by
    have Eb := ev_mat (mat := S.mat A) (rows := S.rows) (cols := S.cols) b 0
    have Eu := ev_mat (mat := S.mat A) (rows := S.rows) (cols := S.cols) (us (T.leaf r)) 0
    rw [hbr, hbc, hbm] at Eb
    rw [hur, huc, hum] at Eu
    simpa [sumForm, sumTerms] using ev_mul Eb Eu 0 0
  refine Shape.idOK_of_ev (F := rowValAt pf c L T.J T.len (fun a => leafValAt pf c L (T.len a) (T.lit a)) r) ?_ Ev2
    (by rw [T.row_eq r hr])
  have hEu : ∀ a < T.nl, Ev (S.mat A) S.rows S.cols [(0, us a, 0)]
      (qOfAt pf c ^ T.len a, 1, leafValAt pf c L (T.len a) (T.lit a)) := fun a ha => by
    obtain ⟨har, hac, ham⟩ := hu a ha
    have E := ev_mat (mat := S.mat A) (rows := S.rows) (cols := S.cols) (us a) 0
    rwa [har, hac, ham] at E
  cases r with
  | empty => exact ev_congr (ev_id 1 0) (by simp [rowLen, rowValAt])
  | join a b =>
    obtain ⟨ha, hb'⟩ := mem_oRows_joinAt pf hr
    refine ev_congr (ev_kron (hEu a ha) (hEu b hb') 0 0) ?_
    simp [rowLen, rowValAt, pow_add]
  | bend a =>
    have ha := mem_oRows_bendAt pf hr
    have h12 : 12 < npAt pf c := by unfold npAt; omega
    obtain ⟨hpr, hpc, hpm⟩ := palSlot_sizesAt pf h h12
    have E12 : Ev (S.mat A) S.rows S.cols [(0, 12, 0)] (qOfAt pf c * 1 * qOfAt pf c, 1, palValAt pf c L 12) := by
      have E := ev_mat (mat := S.mat A) (rows := S.rows) (cols := S.cols) 12 0
      rw [hpr, hpc, hpm, palState_twelveAt] at E
      simpa using E
    have E := ev_mul (ev_kron (ev_kron (ev_id (mat := S.mat A) (rows := S.rows) (cols := S.cols) (qOfAt pf c) 0)
      (hEu a ha) 0 0) (ev_id (qOfAt pf c) 0) 0 0) E12 0 0
    refine ev_congr (ev_sizes E (by show _ = qOfAt pf c ^ (T.len a + 2); rw [pow_add]; ring) rfl) ?_
    simp [rowValAt, rowLen]
  | pal k =>
    have hk := mem_oRows_palAt pf hr
    obtain ⟨her, hec, hem⟩ := encSlot_sizesAt pf h hk
    have E := ev_mat (mat := S.mat A) (rows := S.rows) (cols := S.cols) (encSlotAt pf c k) 0
    rw [her, hec, hem, wsize_carW_wT] at E
    exact ev_congr E (by simp [rowLen, rowValAt])
  | capX =>
    have h12 : 12 < npAt pf c := by unfold npAt; omega
    have h14 : 14 < npAt pf c := by unfold npAt; omega
    obtain ⟨hpr, hpc, hpm⟩ := palSlot_sizesAt pf h h12
    obtain ⟨her, hec, hem⟩ := encSlot_sizesAt pf h h14
    have E := ev_capXLhsAt pf (mat := S.mat A) (rows := S.rows) (cols := S.cols) (c := c) (k := 12)
      (cu := palValAt pf c L 12) (w := encValAt pf c L T.J 14)
      ⟨by rw [hpr, palState_twelveAt]; ring, by rw [hpc, pow_zero], hpm⟩
      ⟨by rw [her, wsize_carW_wT]; rfl, by rw [hec, pow_zero], hem⟩
    exact ev_congr E (by simp [rowLen, rowValAt])

end Rows

end SymPlGH.Decision.Compile.Bal.OrdPal
