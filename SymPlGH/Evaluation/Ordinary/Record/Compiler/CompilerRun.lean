module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerScan

/-!
# Running groups of layers on words

See Lemma 17.27. Local facts on the layers of the compiled expression: a
guarded role fits a word containing its input word at its position and replaces it by its
output word, its readers changing nothing (`run_guarded`); a bare role likewise (`run_plain`);
the exchanges bringing a line across odd legs move it next to them (`run_exchanges`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

variable {N : ℕ} {W : Type} (words : W → List (LineLetter N))

/-- Running a concatenation of layer lists runs the first list and then the second. -/
theorem runLayers_append : ∀ (w : List (CompiledLetter N)) (L₁ L₂ : List (Layer N W)),
    runLayers words w (L₁ ++ L₂) = (runLayers words w L₁).bind fun w' => runLayers words w' L₂
  | w, [], L₂ => rfl
  | w, ℓ :: L₁, L₂ => by
    simp only [List.cons_append, runLayers]
    split_ifs
    · exact runLayers_append _ L₁ L₂
    · rfl

/-- A reader on the letter at its position changes nothing. -/
theorem run_read (w : List (CompiledLetter N)) (p : ℕ) (a : CompiledLetter N)
    (h : w[p]? = some a) : runLayers words w [⟨p, .read a⟩] = some w := by
  have hp : p < w.length := by
    by_contra hn; rw [List.getElem?_eq_none (by omega)] at h; simp at h
  have hfit : (⟨p, .read a⟩ : Layer N W).Fits w := by
    refine ⟨by simp [LayerOp.input]; omega, ?_⟩
    simp only [LayerOp.input, List.length_singleton]
    rw [List.take_one, List.head?_drop, h]; rfl
  simp only [runLayers, hfit, ↓reduceIte]
  congr 1
  simpa [Layer.apply, LayerOp.input, LayerOp.output] using Layer.split_of_fits _ w hfit

/-- Readers on the letters at their positions change nothing. -/
theorem run_reads (w : List (CompiledLetter N)) :
    ∀ (L : List (ℕ × CompiledLetter N)), (∀ q ∈ L, w[q.1]? = some q.2) →
      runLayers words w (L.map fun q => (⟨q.1, .read q.2⟩ : Layer N W)) = some w
  | [], _ => rfl
  | q :: L, h => by
    simp only [List.map_cons]
    rw [show (⟨q.1, .read q.2⟩ : Layer N W) :: L.map (fun q => (⟨q.1, .read q.2⟩ : Layer N W)) =
      [⟨q.1, .read q.2⟩] ++ L.map (fun q => ⟨q.1, .read q.2⟩) from rfl, runLayers_append,
      run_read words w q.1 q.2 (h q (by simp))]
    exact run_reads w L fun q' hq' => h q' (List.mem_cons_of_mem _ hq')

/-- Every entry of the sorted ports is a letter of the word at its recorded position. -/
theorem mem_sortPorts {ws : List (CompiledLetter N)} {q : ℕ × CompiledLetter N}
    (h : q ∈ sortPorts ws) : ws[q.1]? = some q.2 := by
  unfold sortPorts at h
  obtain ⟨⟨a, i⟩, hm, hq⟩ := List.mem_filterMap.mp h
  rw [List.mk_mem_zipIdx_iff_getElem?] at hm
  cases a with
  | line _ _ => simp at hq
  | even => simp only [Option.some.injEq] at hq; rw [← hq]; exact hm
  | odd _ => simp only [Option.some.injEq] at hq; rw [← hq]; exact hm

/-- A role at the position of its input word replaces it by its output word. -/
theorem run_role (l r : List (CompiledLetter N)) (k : CompiledRole N W) :
    runLayers words (l ++ k.input ++ r) [⟨l.length, .role k⟩] =
      some (l ++ k.output words ++ r) := by
  have hfit : (⟨l.length, .role k⟩ : Layer N W).Fits (l ++ k.input ++ r) := by
    refine ⟨by simp [LayerOp.input], ?_⟩
    simp [LayerOp.input]
  simp only [runLayers, hfit, ↓reduceIte]
  simp [Layer.apply, LayerOp.input, LayerOp.output, List.drop_append]

/-- **A guarded role** at the position of its input word replaces it by its output word. -/
theorem run_guarded (l r : List (CompiledLetter N)) (k : CompiledRole N W) :
    runLayers words (l ++ k.input ++ r) ((Group.guarded l.length k).layers words) =
      some (l ++ k.output words ++ r) := by
  simp only [Group.layers]
  rw [runLayers_append, runLayers_append]
  have hreads : ∀ (ws : List (CompiledLetter N)) (w : List (CompiledLetter N)),
      w = l ++ ws ++ r →
      runLayers words w ((sortPorts ws).map fun p => (⟨l.length + p.1, .read p.2⟩ : Layer N W)) =
        some w := by
    intro ws w hw
    have := run_reads words w ((sortPorts ws).map fun p => (l.length + p.1, p.2)) (by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      have := mem_sortPorts hp
      rw [hw, List.append_assoc, List.getElem?_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left]
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp this).1]
      exact this)
    simpa [List.map_map, Function.comp_def] using this
  rw [hreads _ _ rfl, Option.bind_some, run_role, Option.bind_some, hreads _ _ rfl]

/-- A bare role at the position of its input word replaces it by its output word. -/
theorem run_plain (l r : List (CompiledLetter N)) (k : CompiledRole N W) :
    runLayers words (l ++ k.input ++ r) ((Group.plain l.length k).layers words) =
      some (l ++ k.output words ++ r) :=
  run_role words l r k

/-- **The exchanges of a line across odd legs** move it to their right. -/
theorem run_exchanges (ℓ : LineLetter N) (rest : List (CompiledLetter N)) (c : ℕ) :
    ∀ (done : List (ℕ × Bool)) (L : List (CompiledLetter N)) (s : ℕ), c + s = L.length →
      runLayers words (L ++ [CompiledLetter.ofLine ℓ] ++ done.map (fun d => .odd d.2) ++ rest)
        (((done.zipIdx s).map fun p => Group.guarded (c + p.2) (.exch ℓ p.1.2)).flatMap
          (Group.layers words)) =
      some (L ++ done.map (fun d => .odd d.2) ++ [CompiledLetter.ofLine ℓ] ++ rest)
  | [], L, s, _ => by simp [runLayers]
  | d :: ds, L, s, hcs => by
    simp only [List.zipIdx_cons, List.map_cons, List.flatMap_cons]
    rw [runLayers_append]
    have h1 : L ++ [CompiledLetter.ofLine ℓ] ++
        CompiledLetter.odd d.2 :: ds.map (fun d => CompiledLetter.odd d.2) ++ rest =
        L ++ (CompiledRole.exch ℓ d.2 : CompiledRole N W).input ++
          (ds.map (fun d => CompiledLetter.odd d.2) ++ rest) := by
      simp [CompiledRole.input]
    rw [h1, show c + s = L.length from hcs, run_guarded, Option.bind_some]
    have h2 : L ++ (CompiledRole.exch ℓ d.2 : CompiledRole N W).output words ++
        (ds.map (fun d => CompiledLetter.odd d.2) ++ rest) =
        (L ++ [CompiledLetter.odd d.2]) ++ [CompiledLetter.ofLine ℓ] ++
          ds.map (fun d => CompiledLetter.odd d.2) ++ rest := by
      simp [CompiledRole.output]
    rw [h2, run_exchanges ℓ rest c ds (L ++ [CompiledLetter.odd d.2]) (s + 1) (by simp; omega)]
    simp

end SymPlGH.Evaluation.Ordinary.TypedRecord
