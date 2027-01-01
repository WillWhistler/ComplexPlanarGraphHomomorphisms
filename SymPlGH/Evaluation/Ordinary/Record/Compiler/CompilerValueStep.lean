module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueRun
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerStep

/-!
# Steps of the scan on product vectors

See Section 17. A scan state with a combination of product vectors of classes on
its word is followed by another (`VStep`) when the groups appended send the first combination to
the second. A role at the focus (`vstep_guarded`), a weight consumed at the focus after its line is
brought across the done legs (`vstep_field`), and runs of line exchanges are such steps; the
class-diagonal roles act on the classes at the focus only.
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

/-- Two families of classes with coefficients give the same functional on class lists. -/
def FamEq {ι ι' : Type} [Fintype ι] [Fintype ι'] (F : ι → 𝕜 × List (Fin n))
    (F' : ι' → 𝕜 × List (Fin n)) : Prop :=
  ∀ φ : List (Fin n) → 𝕜, ∑ j, (F j).1 * φ (F j).2 = ∑ j, (F' j).1 * φ (F' j).2

/-- **A step of the scan on product vectors**: the groups appended from `st` to `st'` send the
combination `F` on the word of `st` to the combination `F'` on the word of `st'`. -/
def VStep (st st' : ScanState N W) {ι ι' : Type} [Fintype ι] [Fintype ι']
    (F : ι → 𝕜 × List (Fin n)) (F' : ι' → 𝕜 × List (Fin n)) : Prop :=
  ∃ gs : List (Group N W), st'.groups = st.groups ++ gs ∧
    runVec mat st.word (vecOf cc st.word F (st.word.map ρ.letter))
        (gs.flatMap (Group.layers ρ.words)) =
      some ⟨st'.word, vecOf cc st'.word F' (st'.word.map ρ.letter)⟩

/-- Every scan state steps to itself on product vectors. -/
theorem vstep_refl (st : ScanState N W) {ι : Type} [Fintype ι] (F : ι → 𝕜 × List (Fin n)) :
    VStep cc mat st st F F :=
  ⟨[], by simp, rfl⟩

/-- Value steps of the scan compose. -/
theorem vstep_trans {st st' st'' : ScanState N W} {ι ι' ι'' : Type} [Fintype ι] [Fintype ι']
    [Fintype ι''] {F : ι → 𝕜 × List (Fin n)} {F' : ι' → 𝕜 × List (Fin n)}
    {F'' : ι'' → 𝕜 × List (Fin n)} (h₁ : VStep cc mat st st' F F')
    (h₂ : VStep cc mat st' st'' F' F'') : VStep cc mat st st'' F F'' := by
  obtain ⟨g₁, e₁, r₁⟩ := h₁
  obtain ⟨g₂, e₂, r₂⟩ := h₂
  refine ⟨g₁ ++ g₂, by rw [e₂, e₁, List.append_assoc], ?_⟩
  rw [List.flatMap_append, runVec_append, r₁, Option.bind_some, r₂]

/-- `VStep` depends on the families only through their functionals, and on the target only
through its groups and its word. -/
theorem vstep_congr {st st₁ st₂ : ScanState N W} {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι']
    [Fintype κ] [Fintype κ'] {F : ι → 𝕜 × List (Fin n)} {F₁ : ι' → 𝕜 × List (Fin n)}
    {G : κ → 𝕜 × List (Fin n)} {G₁ : κ' → 𝕜 × List (Fin n)}
    (h : VStep cc mat st st₁ F F₁) (hg : st₂.groups = st₁.groups) (hw : st₂.word = st₁.word)
    (hF : FamEq F G) (hF₁ : FamEq F₁ G₁) : VStep cc mat st st₂ G G₁ := by
  obtain ⟨gs, e, r⟩ := h
  refine ⟨gs, hg.trans e, ?_⟩
  rw [vecOf_congr cc st.word G F (fun φ => (hF φ).symm), r, hw,
    vecOf_congr cc st₁.word F₁ G₁ hF₁]

omit mat in
/-- Line letters have sort count zero. -/
theorem sortCount_lines (Ls : List (LineLetter N)) :
    sortCount (Ls.map CompiledLetter.ofLine) = 0 := by
  induction Ls with
  | nil => rfl
  | cons a Ls ih => simpa [sortCount] using ih

omit mat in
/-- The sort count of the odd letters of the done legs is the number of done legs. -/
theorem sortCount_odds (ds : List (ℕ × Bool)) :
    sortCount (ds.map fun d : ℕ × Bool => CompiledLetter.odd (N := N) d.2) = ds.length := by
  induction ds with
  | nil => rfl
  | cons a ds ih => simp [sortCount, ih]

omit mat in
/-- The sort count of the item letters is the number of items. -/
theorem sortCount_items (I : List Item) : sortCount (I.map (itemLetter (N := N))) = I.length := by
  induction I with
  | nil => rfl
  | cons a I ih => cases a <;> simp [sortCount, itemLetter, ih]

/-- **A guarded role at the focus** on a combination of product vectors. -/
theorem vstep_guarded (st : ScanState N W) (k : CompiledRole N W) (I J rest : List Item)
    (hitems : st.items = I ++ rest) (hin : I.map itemLetter = k.input)
    (hout : J.map itemLetter = k.output ρ.words)
    {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → 𝕜) (D cs R : ι → List (Fin n))
    (hD : ∀ j, (D j).length = st.done.length) (hcs : ∀ j, (cs j).length = I.length)
    (g : List (Fin n) → κ → 𝕜 × List (Fin n))
    (hg : ∀ j t, (g (cs j) t).2.length = J.length)
    (hlaw : ∀ j, roleValue mat k *ᵥ wv cc k.input (cs j) =
      vecOf cc (k.output ρ.words) (g (cs j)) ((k.output ρ.words).map ρ.letter)) :
    VStep cc mat st { st with items := J ++ rest, groups := st.groups ++ [Group.guarded st.focus k] }
      (fun j => (a j, D j ++ cs j ++ R j))
      (fun p : ι × κ => (a p.1 * (g (cs p.1) p.2).1, D p.1 ++ (g (cs p.1) p.2).2 ++ R p.1)) := by
  refine ⟨[Group.guarded st.focus k], rfl, ?_⟩
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hw : st.word = (st.lines.map CompiledLetter.ofLine ++
      st.done.map (fun d : ℕ × Bool => CompiledLetter.odd d.2)) ++ k.input ++ rest.map itemLetter := by
    rw [word_eq, hitems, List.map_append, hin]; simp only [List.append_assoc]
  have hw' : ScanState.word { st with items := J ++ rest, groups := st.groups ++ [Group.guarded st.focus k] } =
      (st.lines.map CompiledLetter.ofLine ++
        st.done.map (fun d : ℕ × Bool => CompiledLetter.odd d.2)) ++ k.output ρ.words ++
          rest.map itemLetter := by
    simp [ScanState.word, hout]
  rw [hw', focus_eq, hw]
  have hsI : sortCount k.input = I.length := by rw [← hin, sortCount_items]
  have hsJ : sortCount (k.output ρ.words) = J.length := by rw [← hout, sortCount_items]
  exact runVec_guarded cc mat _ _ k a D cs R
    (fun j => by simp [sortCount_lines, sortCount_odds, hD j]) (fun j => by rw [hcs j, hsI]) g
    (fun j t => by rw [hg j t, hsJ]) hlaw

/-- **A class-diagonal guarded role at the focus**: the classes at the focus are replaced, the
coefficient multiplied. -/
theorem vstep_diag (st : ScanState N W) (k : CompiledRole N W) (I J rest : List Item)
    (hitems : st.items = I ++ rest) (hin : I.map itemLetter = k.input)
    (hout : J.map itemLetter = k.output ρ.words)
    {ι : Type} [Fintype ι] (a : ι → 𝕜) (D cs R : ι → List (Fin n))
    (hD : ∀ j, (D j).length = st.done.length) (hcs : ∀ j, (cs j).length = I.length)
    (f : List (Fin n) → 𝕜) (h : List (Fin n) → List (Fin n))
    (hh : ∀ j, (h (cs j)).length = J.length)
    (hlaw : ∀ j, roleValue mat k *ᵥ wv cc k.input (cs j) =
      f (cs j) • wv cc (k.output ρ.words) (h (cs j))) :
    VStep cc mat st { st with items := J ++ rest, groups := st.groups ++ [Group.guarded st.focus k] }
      (fun j => (a j, D j ++ cs j ++ R j))
      (fun j => (a j * f (cs j), D j ++ h (cs j) ++ R j)) := by
  have := vstep_guarded cc mat st k I J rest hitems hin hout a D cs R hD hcs
    (fun c (_ : Unit) => (f c, h c)) (fun j _ => hh j)
    (fun j => by rw [hlaw j, vecOf_unit])
  refine vstep_congr cc mat this rfl rfl (fun φ => rfl) (fun φ => ?_)
  simp [Fintype.sum_prod_type]

section Laws

variable {U : Fin n → Fin n → 𝕜} {wt : LineLetter N → Fin n → 𝕜} (hlaws : RoleLaws cc mat U wt)
include hlaws

/-- Exchanges of a line past an odd strand preserve classes. -/
theorem preserving_exch (ℓ : LineLetter N) (o : Bool) : Preserving cc mat (.exch ℓ o) := by
  refine ⟨by simp [CompiledRole.input, CompiledRole.output, sortCount], fun cs hcs => ?_⟩
  obtain ⟨C, rfl⟩ : ∃ C, cs = [C] :=
    List.length_eq_one_iff.mp (by simpa [CompiledRole.input, sortCount] using hcs)
  exact hlaws.exch ℓ o C

/-- Swaps of lines preserve classes. -/
theorem preserving_swap (ℓ ℓ' : LineLetter N) : Preserving cc mat (.swap ℓ ℓ') := by
  refine ⟨by simp [CompiledRole.input, CompiledRole.output, sortCount], fun cs hcs => ?_⟩
  obtain rfl : cs = [] :=
    List.length_eq_zero_iff.mp (by simpa [CompiledRole.input, sortCount] using hcs)
  exact hlaws.swap ℓ ℓ'

/-- Blocks preserve classes. -/
theorem preserving_block (w : W) : Preserving cc mat (.block w) := by
  refine ⟨by simp [CompiledRole.input, CompiledRole.output, sortCount, sortCount_lines], fun cs hcs => ?_⟩
  obtain ⟨C, rfl⟩ : ∃ C, cs = [C] :=
    List.length_eq_one_iff.mp (by simpa [CompiledRole.input, sortCount] using hcs)
  exact hlaws.block w C

/-- **A class-diagonal weight at the focus**: the last line brought across the done legs, then the
role consuming it with the head item. -/
theorem vstep_field (st : ScanState N W) (k : CompiledRole N W) (Ls : List (LineLetter N))
    (ℓ : LineLetter N) (it : Item) (J rest : List Item)
    (hlines : st.lines = Ls ++ [ℓ]) (hitems : st.items = it :: rest)
    (hin : k.input = [CompiledLetter.ofLine ℓ, itemLetter it])
    (hout : J.map itemLetter = k.output ρ.words)
    {ι : Type} [Fintype ι] (a : ι → 𝕜) (D cs R : ι → List (Fin n))
    (hD : ∀ j, (D j).length = st.done.length) (hcs : ∀ j, (cs j).length = 1)
    (hR : ∀ j, (R j).length = rest.length)
    (f : List (Fin n) → 𝕜) (h : List (Fin n) → List (Fin n))
    (hh : ∀ j, (h (cs j)).length = J.length)
    (hlaw : ∀ j, roleValue mat k *ᵥ wv cc k.input (cs j) =
      f (cs j) • wv cc (k.output ρ.words) (h (cs j))) :
    VStep cc mat st
      { lines := Ls, done := st.done, items := J ++ rest,
        groups := st.bringLine.groups ++ [Group.guarded st.bringLine.focus k] }
      (fun j => (a j, D j ++ cs j ++ R j))
      (fun j => (a j * f (cs j), D j ++ h (cs j) ++ R j)) := by
  have hbl : st.bringLine = { st with lines := Ls, groups := st.groups ++
      (st.done.zipIdx.map fun p => Group.guarded (st.lines.length - 1 + p.2) (.exch ℓ p.1.2)) } := by
    simp [ScanState.bringLine, hlines]
  rw [hbl]
  refine ⟨(st.done.zipIdx.map fun p => Group.guarded (st.lines.length - 1 + p.2) (.exch ℓ p.1.2)) ++
    [Group.guarded (Ls.length + st.done.length) k], ?_, ?_⟩
  · simp [ScanState.focus, List.append_assoc]
  · rw [List.flatMap_append, runVec_append]
    have hpos : (st.done.zipIdx.map fun p => Group.guarded (st.lines.length - 1 + p.2)
        (CompiledRole.exch (W := W) ℓ p.1.2)) =
        (st.done.zipIdx 0).map fun p => Group.guarded (Ls.length + p.2) (.exch ℓ p.1.2) := by
      simp [hlines]
    rw [hpos]
    have hw : st.word = Ls.map CompiledLetter.ofLine ++ [CompiledLetter.ofLine ℓ] ++
        st.done.map (fun d : ℕ × Bool => CompiledLetter.odd d.2) ++ (it :: rest).map itemLetter := by
      simp [ScanState.word, hlines, hitems]
    have hex := run_exchanges ρ.words ℓ ((it :: rest).map itemLetter) (Ls.length) st.done
      (Ls.map CompiledLetter.ofLine) 0 (by simp)
    rw [hw, runVec_preserving_guarded cc mat _ _ _ (by
      intro g hg
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hg
      exact ⟨_, _, rfl, preserving_exch cc mat hlaws ℓ p.1.2⟩) hex _ (fun j => by
        rw [sortCount_append, sortCount_append, sortCount_append, sortCount_lines, sortCount_odds,
          sortCount_items]
        simp [sortCount, hD j, hcs j, hR j]; omega), Option.bind_some]
    have hw2 : Ls.map CompiledLetter.ofLine ++ st.done.map (fun d : ℕ × Bool => CompiledLetter.odd d.2) ++
        [CompiledLetter.ofLine ℓ] ++ (it :: rest).map itemLetter =
        (Ls.map CompiledLetter.ofLine ++ st.done.map (fun d : ℕ × Bool => CompiledLetter.odd d.2)) ++
          k.input ++ rest.map itemLetter := by simp [hin]
    have hlen : Ls.length + st.done.length =
        (Ls.map CompiledLetter.ofLine ++ st.done.map (fun d : ℕ × Bool => CompiledLetter.odd d.2)).length := by
      simp
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hw' : ∀ gs : List (Group N W), ScanState.word ⟨Ls, st.done, J ++ rest, gs⟩ =
        (Ls.map CompiledLetter.ofLine ++ st.done.map (fun d : ℕ × Bool => CompiledLetter.odd d.2)) ++
          k.output ρ.words ++ rest.map itemLetter := fun gs => by
      simp [ScanState.word, hout]
    rw [hw2, hlen, hw']
    have hsI : sortCount k.input = 1 := by rw [hin]; cases it <;> simp [sortCount, itemLetter]
    have hsJ : sortCount (k.output ρ.words) = J.length := by rw [← hout, sortCount_items]
    have key := runVec_guarded cc mat (Ls.map CompiledLetter.ofLine ++
        st.done.map (fun d : ℕ × Bool => CompiledLetter.odd d.2)) (rest.map itemLetter) k a D cs R
      (fun j => by simp [sortCount_lines, sortCount_odds, hD j]) (fun j => by rw [hcs j, hsI])
      (fun c (_ : Unit) => (f c, h c)) (fun j _ => by rw [hh j, hsJ])
      (fun j => by rw [hlaw j, vecOf_unit])
    have hfam : FamEq (fun p : ι × Unit => (a p.1 * (f (cs p.1), h (cs p.1)).1,
        D p.1 ++ (f (cs p.1), h (cs p.1)).2 ++ R p.1))
        (fun j => (a j * f (cs j), D j ++ h (cs j) ++ R j)) := fun φ => by
      simp [Fintype.sum_prod_type]
    rw [key, vecOf_congr cc _ _ _ hfam]

end Laws

end SymPlGH.Evaluation.Ordinary.TypedRecord
