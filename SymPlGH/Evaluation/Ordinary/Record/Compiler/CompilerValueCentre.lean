module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueStep

/-!
# The centre events of the scan on product vectors

See Section 17. At the centre of a
vertex of class `C` the even weight multiplies by `wt ℓ C`, a pair of legs copies the class onto
both legs, the odd weight multiplies by `wt ℓ C` and turns the centre into a leg of class `C`, the
counit removes the class (`vcentre_open`, `vcentre_close`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement
open scoped Matrix

variable {N : ℕ} {W : Type}
  {L : ExactFieldPresentation} {T : TypedRecordTables L} {ρ : CompiledRoles T N W}
  {𝕜 : Type} [CommRing 𝕜] {dim : Fin T.letters → ℕ} {n : ℕ} (cc : ClassCoords ρ (𝕜 := 𝕜) dim n)
  (mat : ∀ k, Matrix (WordIdx dim (T.signature.output k)) (WordIdx dim (T.signature.input k)) 𝕜)

/-- `VStep` with a target family given pointwise. -/
theorem vstep_congr_fam {st st₁ st₂ : ScanState N W} {ι ι' : Type} [Fintype ι] [Fintype ι']
    {F : ι → 𝕜 × List (Fin n)} {F₁ G₁ : ι' → 𝕜 × List (Fin n)}
    (h : VStep cc mat st st₁ F F₁) (hg : st₂.groups = st₁.groups) (hw : st₂.word = st₁.word)
    (hF : ∀ j, F₁ j = G₁ j) : VStep cc mat st st₂ F G₁ :=
  vstep_congr cc mat h hg hw (fun _ => rfl) (fun φ => by simp only [hF])

/-- The coefficient of a singleton class list. -/
def single1 (f : Fin n → 𝕜) : List (Fin n) → 𝕜
  | [C] => f C
  | _ => 0

/-- The class list `[C, C]` of a singleton. -/
def double1 : List (Fin n) → List (Fin n)
  | [C] => [C, C]
  | _ => []

variable {U : Fin n → Fin n → 𝕜} {wt : LineLetter N → Fin n → 𝕜} (hlaws : RoleLaws cc mat U wt)
include hlaws

variable (hN : 0 < N) (steps : List SymPlGH.Geometry.WalkStep)

/-- **The even weight at a centre of class `s`**: brought across the done legs, it multiplies by
`wt ℓ s`. -/
theorem vstep_evenField (st : ScanState N W) (u : ℕ) (Ls : List (LineLetter N)) (R : List Item)
    (hitems : st.items = Item.centre u :: R)
    (hl' : st.lines = Ls ++ [vertexLine hN steps u])
    (hev : vertexLine hN steps u = (residue hN (degreeAt steps u), false))
    {ι : Type} [Fintype ι] (a : ι → 𝕜) (D : ι → List (Fin n)) (s : ι → Fin n)
    (Rc : ι → List (Fin n)) (hD : ∀ j, (D j).length = st.done.length)
    (hR : ∀ j, (Rc j).length = R.length) :
    VStep cc mat st
      { st.bringLine with groups := st.bringLine.groups ++
          [Group.guarded st.bringLine.focus (.evenField (residue hN (degreeAt steps u)))] }
      (fun j => (a j, D j ++ [s j] ++ Rc j))
      (fun j => (a j * wt (vertexLine hN steps u) (s j), D j ++ [s j] ++ Rc j)) := by
  obtain ⟨b1, b2, b3⟩ := bringLine_of hl'
  have := vstep_field cc mat hlaws st (.evenField (residue hN (degreeAt steps u))) Ls
    (vertexLine hN steps u) (Item.centre u) [Item.centre u] R hl' hitems (by rw [hev]; rfl) rfl
    a D (fun j => [s j]) Rc hD (fun _ => rfl) hR
    (single1 (wt (residue hN (degreeAt steps u), false))) id (fun _ => rfl)
    (fun j => hlaws.evenField _ (s j))
  refine vstep_congr_fam cc mat this rfl (by simp [ScanState.word, b1, b2, b3, hitems])
    (fun j => ?_)
  simp [single1, hev]

/-- **The centre of `u` before its leg `i`** on product vectors: the weight of `u` if due, then a
pair of legs carrying the class of the centre, or the odd weight. -/
theorem vcentre_open (st : ScanState N W) (u i : ℕ) (R : List Item) (Ls : List (LineLetter N))
    (hitems : st.items = Item.centre u :: R)
    (hboth : EvenDue steps u i false → 2 ≤ legCount steps u - i)
    (hlines : st.lines = Ls ++
      (if EvenDue steps u i false ∨ ¬ 2 ≤ legCount steps u - i then [vertexLine hN steps u] else []))
    (hodd : ¬ 2 ≤ legCount steps u - i →
      vertexLine hN steps u = (residue hN (degreeAt steps u), !outN steps (legPos steps u i)))
    {ι : Type} [Fintype ι] (a : ι → 𝕜) (D : ι → List (Fin n)) (s : ι → Fin n)
    (Rc : ι → List (Fin n)) (hD : ∀ j, (D j).length = st.done.length)
    (hR : ∀ j, (Rc j).length = R.length) :
    VStep cc mat st (centreEvent hN steps u i false st)
      (fun j => (a j, D j ++ [s j] ++ Rc j))
      (fun j => (a j * (if EvenDue steps u i false ∨ ¬ 2 ≤ legCount steps u - i then
          wt (vertexLine hN steps u) (s j) else 1),
        D j ++ (if 2 ≤ legCount steps u - i then [s j, s j, s j] else [s j]) ++ Rc j)) := by
  set o := outN steps (legPos steps u i) with ho
  obtain ⟨st1, h1, hl1, hd1, hi1, hst1⟩ : ∃ st1 : ScanState N W,
      VStep cc mat st st1 (fun j => (a j, D j ++ [s j] ++ Rc j))
        (fun j => (a j * (if EvenDue steps u i false then wt (vertexLine hN steps u) (s j) else 1),
          D j ++ [s j] ++ Rc j)) ∧
      st1.lines = (Ls ++ if ¬ 2 ≤ legCount steps u - i then [vertexLine hN steps u] else []) ∧
      st1.done = st.done ∧ st1.items = st.items ∧
      centreEvent hN steps u i false st =
        if 2 ≤ legCount steps u - i then
          { st1.emit [Group.guarded st1.focus .copy, Group.guarded st1.focus (.cup o)] with
            items := Item.leg o :: Item.leg (!o) :: st1.items }
        else
          { st1.bringLine with
            items := Item.leg o :: st1.bringLine.items.tail
            groups := st1.bringLine.groups ++
              [Group.guarded st1.bringLine.focus (.oddField (residue hN (degreeAt steps u)) o)] } := by
    by_cases he : EvenDue steps u i false
    · have h2 := hboth he
      have hl' : st.lines = Ls ++ [vertexLine hN steps u] := by simpa [he] using hlines
      have hev : vertexLine hN steps u = (residue hN (degreeAt steps u), false) := by
        simp [vertexLine, he.1]
      obtain ⟨b1, b2, b3⟩ := bringLine_of hl'
      refine ⟨{ st.bringLine with groups := st.bringLine.groups ++
          [Group.guarded st.bringLine.focus (.evenField (residue hN (degreeAt steps u)))] }, ?_, ?_,
          ?_, ?_, ?_⟩
      · refine vstep_congr_fam cc mat (vstep_evenField cc mat hlaws hN steps st u Ls R hitems hl' hev
          a D s Rc hD hR) rfl rfl (fun j => ?_)
        simp [he]
      · simp [b1, h2]
      · simp [b2]
      · simp [b3]
      · simp only [centreEvent, he, ↓reduceIte]; rfl
    · refine ⟨st, vstep_congr_fam cc mat (vstep_refl cc mat st _) rfl rfl (fun j => by simp [he]),
        by simpa [he] using hlines, rfl, rfl, ?_⟩
      simp only [centreEvent, he, ↓reduceIte]; rfl
  rw [hst1]
  by_cases h2 : 2 ≤ legCount steps u - i
  · simp only [h2, not_true_eq_false, ↓reduceIte, List.append_nil] at hl1 ⊢
    let stA : ScanState N W :=
      { st1 with
        items := Item.centre u :: Item.centre u :: R
        groups := st1.groups ++ [Group.guarded st1.focus .copy] }
    have hA := vstep_diag cc mat st1 .copy [Item.centre u] [Item.centre u, Item.centre u] R
      (by rw [hi1, hitems]; rfl) rfl rfl
      (fun j => a j * (if EvenDue steps u i false then wt (vertexLine hN steps u) (s j) else 1))
      D (fun j => [s j]) Rc (fun j => by rw [hd1]; exact hD j) (fun _ => rfl) (single1 fun _ => 1)
      double1 (fun _ => rfl) (fun j => (hlaws.copy (s j)).trans (by simp [single1, double1]; rfl))
    have hB := vstep_diag cc mat stA (.cup o) [Item.centre u] [Item.leg o, Item.leg (!o)]
      (Item.centre u :: R) rfl rfl rfl
      (fun j => a j * (if EvenDue steps u i false then wt (vertexLine hN steps u) (s j) else 1))
      D (fun j => [s j]) (fun j => s j :: Rc j) (fun j => by simp [stA, hd1, hD j]) (fun _ => rfl)
      (single1 fun _ => 1) double1 (fun _ => rfl)
      (fun j => (hlaws.cup o (s j)).trans (by simp [single1, double1]; rfl))
    have hA' := vstep_congr_fam cc mat hA (st₂ := stA) rfl rfl (G₁ := fun j =>
      (a j * (if EvenDue steps u i false then wt (vertexLine hN steps u) (s j) else 1),
        D j ++ [s j] ++ (s j :: Rc j))) (fun j => by simp [single1, double1])
    refine vstep_congr_fam cc mat (vstep_trans cc mat h1 (vstep_trans cc mat hA' hB))
      (by simp [stA, ScanState.emit, ScanState.focus]) (by simp [ScanState.word, ScanState.emit, stA, hi1, hitems])
      (fun j => ?_)
    simp [single1, double1]
  · simp only [h2, not_false_eq_true, ↓reduceIte] at hl1 ⊢
    have hv : vertexLine hN steps u = (residue hN (degreeAt steps u), !o) := hodd h2
    have hne : ¬ EvenDue steps u i false := fun he => h2 (hboth he)
    obtain ⟨b1, b2, b3⟩ := bringLine_of hl1
    have hF := vstep_field cc mat hlaws st1 (.oddField (residue hN (degreeAt steps u)) o) Ls
      (vertexLine hN steps u) (Item.centre u) [Item.leg o] R hl1 (by rw [hi1, hitems])
      (by rw [hv]; rfl) rfl
      (fun j => a j * (if EvenDue steps u i false then wt (vertexLine hN steps u) (s j) else 1))
      D (fun j => [s j]) Rc (fun j => by rw [hd1]; exact hD j) (fun _ => rfl) hR
      (single1 (wt (residue hN (degreeAt steps u), !o))) id (fun _ => rfl)
      (fun j => hlaws.oddField _ o (s j))
    refine vstep_congr_fam cc mat (vstep_trans cc mat h1 hF) rfl
      (by simp [ScanState.word, b1, b2, b3, hi1, hitems]) (fun j => ?_)
    simp [single1, hne, hv]

/-- **The closing of the centre of `u`** on product vectors: the even weight if due, then the
counit removing the class of the centre. -/
theorem vcentre_close (st : ScanState N W) (u : ℕ) (R : List Item) (Ls : List (LineLetter N))
    (hitems : st.items = Item.centre u :: R)
    (hlines : st.lines = Ls ++ (if EvenDue steps u 0 true then [vertexLine hN steps u] else []))
    {ι : Type} [Fintype ι] (a : ι → 𝕜) (D : ι → List (Fin n)) (s : ι → Fin n)
    (Rc : ι → List (Fin n)) (hD : ∀ j, (D j).length = st.done.length)
    (hR : ∀ j, (Rc j).length = R.length) :
    VStep cc mat st (centreEvent hN steps u 0 true st)
      (fun j => (a j, D j ++ [s j] ++ Rc j))
      (fun j => (a j * (if EvenDue steps u 0 true then wt (vertexLine hN steps u) (s j) else 1),
        D j ++ Rc j)) := by
  obtain ⟨st1, h1, hl1, hd1, hi1, hst1⟩ : ∃ st1 : ScanState N W,
      VStep cc mat st st1 (fun j => (a j, D j ++ [s j] ++ Rc j))
        (fun j => (a j * (if EvenDue steps u 0 true then wt (vertexLine hN steps u) (s j) else 1),
          D j ++ [s j] ++ Rc j)) ∧
      st1.lines = Ls ∧ st1.done = st.done ∧ st1.items = st.items ∧
      centreEvent hN steps u 0 true st =
        { st1.emit [Group.guarded st1.focus .counit] with items := st1.items.tail } := by
    by_cases he : EvenDue steps u 0 true
    · have hl' : st.lines = Ls ++ [vertexLine hN steps u] := by simpa [he] using hlines
      have hev : vertexLine hN steps u = (residue hN (degreeAt steps u), false) := by
        simp [vertexLine, he.1]
      obtain ⟨b1, b2, b3⟩ := bringLine_of hl'
      refine ⟨{ st.bringLine with groups := st.bringLine.groups ++
          [Group.guarded st.bringLine.focus (.evenField (residue hN (degreeAt steps u)))] }, ?_, ?_,
          ?_, ?_, ?_⟩
      · refine vstep_congr_fam cc mat (vstep_evenField cc mat hlaws hN steps st u Ls R hitems hl' hev
          a D s Rc hD hR) rfl rfl (fun j => ?_)
        simp [he]
      · simp [b1]
      · simp [b2]
      · simp [b3]
      · simp only [centreEvent, he, ↓reduceIte]
    · refine ⟨st, vstep_congr_fam cc mat (vstep_refl cc mat st _) rfl rfl (fun j => by simp [he]),
        by simpa [he] using hlines, rfl, rfl, ?_⟩
      simp only [centreEvent, he, ↓reduceIte]
  rw [hst1]
  have hC := vstep_diag cc mat st1 .counit [Item.centre u] [] R (by rw [hi1, hitems]; rfl) rfl rfl
    (fun j => a j * (if EvenDue steps u 0 true then wt (vertexLine hN steps u) (s j) else 1))
    D (fun j => [s j]) Rc (fun j => by rw [hd1]; exact hD j) (fun _ => rfl) (single1 fun _ => 1)
    (fun _ => []) (fun _ => rfl)
    (fun j => (hlaws.counit (s j)).trans (by funext x; simp [single1]; rfl))
  refine vstep_congr_fam cc mat (vstep_trans cc mat h1 hC) (by simp [ScanState.emit])
    (by simp [ScanState.word, ScanState.emit, hi1, hitems]) (fun j => ?_)
  simp [single1]

end SymPlGH.Evaluation.Ordinary.TypedRecord
