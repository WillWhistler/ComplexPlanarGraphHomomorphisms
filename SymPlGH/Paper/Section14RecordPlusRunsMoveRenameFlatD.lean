module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveRenamePlus
public import SymPlGH.Paper.Section14RecordPlusDatumCatalogue

/-!
# The flattening of the catalogue of the datum extends with the program

The program of the words of the strings (`flatD`) writes one block for every node of the program, in order, each block
reading the addresses of the blocks of its children. For a program that refers backwards, appending nodes appends
blocks: the old blocks stay where they are, with their addresses (`flatD_flatExt`). So the catalogue of the expansion
at the kit has a flattening that extends with the program (`plusCatalogue_flatRename`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

section Blocks

variable (wl : ℕ → Word)

/-- The children of a node of a decorated program. -/
def decoKids : DecoNode → List ℕ
  | .cat x y => [x, y]
  | .dual x => [x]
  | .deco _ i => [i]
  | _ => []

theorem blocksFrom_append (lab : ℕ → ℕ → ℕ × ℕ) (A : List ℕ) :
    ∀ (xs ys : WordProgram) (b i : ℕ), blocksFrom wl lab A b i (xs ++ ys) =
      blocksFrom wl lab A b i xs ++ blocksFrom wl lab A (b + blocksLen wl xs) (i + xs.length) ys
  | [], ys, b, i => by simp [blocksFrom, blocksLen]
  | n :: xs, ys, b, i => by
      simp only [List.cons_append, blocksFrom, blocksFrom_append lab A xs ys, List.append_assoc, blocksLen,
        List.length_cons]
      congr 3 <;> omega

theorem addrsFrom_append : ∀ (xs ys : WordProgram) (b : ℕ),
    addrsFrom wl b (xs ++ ys) = addrsFrom wl b xs ++ addrsFrom wl (b + blocksLen wl xs) ys
  | [], ys, b => by simp [addrsFrom, blocksLen]
  | n :: xs, ys, b => by
      simp only [List.cons_append, addrsFrom, addrsFrom_append xs ys, blocksLen, List.cons.injEq, true_and]
      congr 2; omega

theorem blocksFrom_congr (lab : ℕ → ℕ → ℕ × ℕ) (A A' : List ℕ) :
    ∀ (rest : WordProgram) (b i : ℕ), (∀ n ∈ rest, ∀ c ∈ nodeKids n, A'.getD c 0 = A.getD c 0) →
      blocksFrom wl lab A' b i rest = blocksFrom wl lab A b i rest
  | [], _, _, _ => rfl
  | n :: rest, b, i, h => by
      simp only [blocksFrom]
      rw [blocksFrom_congr lab A A' rest _ _ (fun m hm => h m (List.mem_cons_of_mem _ hm))]
      congr 1
      have hn := h n (List.mem_cons_self ..)
      cases n with
      | cat l r =>
          have e1 := hn l (by simp [nodeKids])
          have e2 := hn r (by simp [nodeKids])
          simp only [List.getD_eq_getElem?_getD] at e1 e2
          simp [blockD, e1, e2]
      | dual j =>
          have e1 := hn j (by simp [nodeKids])
          simp only [List.getD_eq_getElem?_getD] at e1
          simp [blockD, e1]
      | empty => rfl
      | letter c o => rfl

theorem spellD_kids (L : ℕ → ℕ × ℕ) (b : ℕ) : ∀ (w : Word), ∀ nd ∈ spellD L b w, ∀ c ∈ decoKids nd,
    c < b + 3 * w.length + 1
  | [], nd, hnd, c, hc => by
      simp only [spellD, List.mem_cons, List.not_mem_nil, or_false] at hnd
      subst hnd; simp [decoKids] at hc
  | x :: w, nd, hnd, c, hc => by
      simp only [spellD, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hnd
      rcases hnd with hnd | rfl | rfl | rfl
      · have := spellD_kids L b w nd hnd c hc
        simp only [List.length_cons]; omega
      · simp [decoKids] at hc
      · simp only [decoKids, List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc; simp only [List.length_cons]; omega
      · simp only [decoKids, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> (simp only [List.length_cons]; omega)

theorem getD_mem_or_zero (A : List ℕ) (c : ℕ) : A.getD c 0 ∈ A ∨ A.getD c 0 = 0 := by
  by_cases h : c < A.length
  · left; rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
  · right; exact List.getD_eq_default _ _ (by omega)

theorem blocksFrom_kids (lab : ℕ → ℕ → ℕ × ℕ) (A : List ℕ) :
    ∀ (rest : WordProgram) (b i : ℕ), ∀ nd ∈ blocksFrom wl lab A b i rest, ∀ c ∈ decoKids nd,
      c < b + blocksLen wl rest ∨ c ∈ A ∨ c = 0
  | [], _, _, nd, hnd, _, _ => absurd hnd List.not_mem_nil
  | n :: rest, b, i, nd, hnd, c, hc => by
      simp only [blocksFrom, List.mem_append] at hnd
      rcases hnd with hnd | hnd
      · cases n with
        | empty =>
            simp only [blockD, List.mem_cons, List.not_mem_nil, or_false] at hnd
            subst hnd; simp [decoKids] at hc
        | letter c' o =>
            have := spellD_kids _ b _ nd hnd c hc
            left; simp only [blocksLen, blockLen]; omega
        | cat l r =>
            simp only [blockD, List.mem_cons, List.not_mem_nil, or_false] at hnd
            rcases hnd with rfl | rfl | rfl <;> simp only [decoKids, List.mem_cons, List.not_mem_nil, or_false] at hc
            · subst hc; exact Or.inr (getD_mem_or_zero A l)
            · subst hc; exact Or.inr (getD_mem_or_zero A r)
            · left; simp only [blocksLen, blockLen]; omega
        | dual j =>
            simp only [blockD, List.mem_cons, List.not_mem_nil, or_false] at hnd
            rcases hnd with rfl | rfl <;> simp only [decoKids, List.mem_cons, List.not_mem_nil, or_false] at hc
            · subst hc; exact Or.inr (getD_mem_or_zero A j)
            · left; simp only [blocksLen, blockLen]; omega
      · rcases blocksFrom_kids lab A rest _ _ nd hnd c hc with h | h
        · left; simp only [blocksLen]; omega
        · exact Or.inr h

theorem nodeKids_eraseAt (k : ℕ) (nd : DecoNode) (c : ℕ) (h : c ∈ nodeKids (nd.eraseAt k)) :
    c ∈ decoKids nd ∨ c = k := by
  cases nd <;> simp_all [DecoNode.eraseAt, nodeKids, decoKids]

theorem kids_lt_of_backward {ws : WordProgram} (h : Backward ws) : ∀ n ∈ ws, ∀ c ∈ nodeKids n, c < ws.length := by
  intro n hn c hc
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hn
  have hb := h k hk
  generalize hx : ws[k] = x at hb hc
  cases x with
  | cat a b => simp only [nodeKids, List.mem_cons, List.not_mem_nil, or_false] at hc; simp only at hb; omega
  | dual a => simp only [nodeKids, List.mem_cons, List.not_mem_nil, or_false] at hc; simp only at hb; omega
  | empty => simp [nodeKids] at hc
  | letter _ _ => simp [nodeKids] at hc

/-- **Appending nodes to a program that refers backwards appends blocks**: the old program of the words is a prefix,
the old nodes keep their addresses, and the children of its nodes lie in it. -/
theorem flatD_ext (ws more : WordProgram) (hb : Backward ws) :
    flatD wl ws <+: flatD wl (ws ++ more) ∧
    (∀ i < ws.length, flatAddrD wl (ws ++ more) i = flatAddrD wl ws i) ∧
    (∀ a < (flatD wl ws).length, ∀ c ∈ nodeKids ((flatD wl ws).getD a .empty), c < (flatD wl ws).length) := by
  have hkids := kids_lt_of_backward hb
  have hA : addrsFrom wl 1 (ws ++ more) = addrsFrom wl 1 ws ++ addrsFrom wl (1 + blocksLen wl ws) more :=
    addrsFrom_append wl ws more 1
  have hAl : (addrsFrom wl 1 ws).length = ws.length := length_addrsFrom wl ws 1
  have hblocks : blocksFrom wl (fun _ _ => (0, 0)) (addrsFrom wl 1 (ws ++ more)) 1 0 ws =
      blocksFrom wl (fun _ _ => (0, 0)) (addrsFrom wl 1 ws) 1 0 ws := by
    apply blocksFrom_congr
    intro n hn c hc
    rw [hA, List.getD_append _ _ _ _ (by rw [hAl]; exact hkids n hn c hc)]
  refine ⟨?_, ?_, ?_⟩
  · unfold flatD decoFlat
    rw [blocksFrom_append, hblocks, ← List.cons_append, eraseDecorated_append]
    exact List.prefix_append _ _
  · intro i hi
    unfold flatAddrD
    rw [hA, List.getD_append _ _ _ _ (by rw [hAl]; exact hi)]
  · intro a ha c hc
    have hlen : (flatD wl ws).length = 1 + blocksLen wl ws := by
      unfold flatD eraseDecorated; rw [List.length_mapIdx, length_decoFlat]
    have ha' : a < (decoFlat wl (fun _ _ => (0, 0)) ws).length := by
      unfold flatD eraseDecorated at ha; rwa [List.length_mapIdx] at ha
    have hget : (flatD wl ws).getD a .empty = (decoFlat wl (fun _ _ => (0, 0)) ws)[a].eraseAt a := by
      unfold flatD eraseDecorated
      rw [List.getD_eq_getElem _ _ (by rw [List.length_mapIdx]; exact ha'), List.getElem_mapIdx]
    rw [hget] at hc
    rcases nodeKids_eraseAt a _ c hc with hc | rfl
    · have hmem := List.getElem_mem ha'
      unfold decoFlat at hmem hc
      rcases List.mem_cons.mp hmem with h0 | hmem
      · rw [h0] at hc; simp [decoKids] at hc
      · rcases blocksFrom_kids wl _ _ ws 1 0 _ hmem c hc with h1 | h1 | h1
        · omega
        · have := (addrsFrom_bounds wl ws 1 c h1).2; omega
        · omega
    · exact ha

end Blocks

section Kit

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted
open SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The catalogue of the expansion at the kit has a flattening that extends with the program.** -/
theorem plusCatalogue_flatRename (B : KitBlocks X) (V : KitBanks B) : (plusCatalogue X B V).FlatRename := by
  intro ws more hb
  obtain ⟨h1, h2, h3⟩ := flatD_ext B.wl ws more hb
  exact ⟨h1, h2, h3⟩

end Kit

end SymPlGH.Paper.Section14Record
