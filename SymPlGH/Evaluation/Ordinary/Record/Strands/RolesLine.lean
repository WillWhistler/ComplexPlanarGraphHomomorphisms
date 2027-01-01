module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.RolesOdd

/-!
# The roles with field lines on transition coordinates

See Theorem 17.23 and Lemma 17.19: a field line is left untagged; its right label determines its left
label and its one homogeneous coordinate, and the dual uses the inverse permutation. At a line endpoint the two
slots are joined by the endpoint matrix, and at a line exchange both sides are followed through their implementing
matrices. The labels carry an abelian group `G` of transitions.
A field line acts on labels by a fixed translation `t` (its permutation `τ⁻¹`, which commutes with the
label action), so its two strands carry the one coordinate `(t, i_σ)` of its constant parity `σ`, at
every label. Then:
* evenField `(g; g')`: `[line t, A] → [A]`: the line pair is capped by the endpoint matrix, the `A`
  strands go from `g` to `g' = g t`;
* oddField `(g; g')`: `[line t, A] → [X]`: the line is capped, the `A` strands go to `g' = g t`, and the
  centre and unit strands are created by a cup at `(g', g')`;
* oddLeaf `g`: `[line t, X] → []`: the line and the `X` are capped, admissible when `g t = 1`;
* exch `(g; g')`: `[line t, X] → [X, line t]`: the line strands cross the four `X` strands, then one letter on
  every strand: the strands of `X` go from the grade `g` read before the exchange to the grade `g'` read after it
  (the exchange of Lemma 17.19, which keeps the grade only when the line is homogeneous), those of the line keep `t`;
* swap: `[line t₁, line t₂] → [line t₂, line t₁]`: four crossings and a transition-preserving scalar
  letter; configuration-free;
* block `(g)`: `[A] → [lines t₁ … t_k, A]`: a letter on each `A` strand (zero unless `t_k ⋯ t₁ = 1`, the
  separate zero case), then one cup per line.
At an inadmissible configuration the letters are zero.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open Strand Matrix

variable {G : Type} [CommGroup G] [DecidableEq G] {n sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  {K : Type} [Field K] (par : Fin sd → ZMod 2)

/-! ## Transition-preserving letters -/

/-- A letter keeping the transition of its strand. -/
def KeepLetter (A : Matrix (Fin sd) (Fin sd) K) : Prop := ∀ y x, A y x ≠ 0 → trOf crd y = trOf crd x

/-- Graded block letters keep the coordinates. -/
theorem keepLetter_blockL (W : G → Matrix (Fin n) (Fin n) K) : KeepLetter crd (gradedL crd (blockL id W)) := by
  intro y x h
  obtain ⟨g', i', g, i, rfl, rfl, hne⟩ := gradedL_ne_zero crd h
  rw [blockL_ne_zero hne, trOf_crd, trOf_crd]; rfl

/-- A step by a keeping letter preserves the tracked transitions. -/
theorem trackStep_keep (i : ℕ) (A : Matrix (Fin sd) (Fin sd) K) (hA : KeepLetter crd A) {ψ : List (Fin sd) → K}
    {C : Prop} {L : List (Option G)} (hψ : SuppIn ψ fun w => C ∧ trList crd w = L) :
    SuppIn (step par (.mat i A) ψ) fun w => C ∧ trList crd w = L := by
  intro w hw
  obtain ⟨hi, u, hu, hC, hL⟩ := suppIn_mat par hψ i A w hw
  refine ⟨hC, ?_⟩
  rw [← hL, trList_set]
  have e := hA _ _ hu
  have hwi : trOf crd w[i] = trOf crd u := by simpa [at', List.getD_eq_getElem?_getD, hi] using e
  apply List.ext_getElem (by simp [trList])
  intro j h1 h2
  simp only [trList, List.getElem_set, List.getElem_map]
  split_ifs with hj
  · subst hj; exact hwi
  · rfl

/-- Running keeping letters preserves the transitions. -/
theorem trackRun_keep : ∀ (Ms : List (ℕ × Matrix (Fin sd) (Fin sd) K)), (∀ p ∈ Ms, KeepLetter crd p.2) →
    ∀ {ψ : List (Fin sd) → K} {C : Prop} {L : List (Option G)}, SuppIn ψ (fun w => C ∧ trList crd w = L) →
    SuppIn (run par (Ms.map fun p => Move.mat p.1 p.2) ψ) fun w => C ∧ trList crd w = L
  | [], _, _, _, _, h => h
  | p :: Ms, hk, _, _, _, h =>
    trackRun_keep Ms (fun q hq => hk q (List.mem_cons_of_mem _ hq))
      (trackStep_keep crd par p.1 p.2 (hk p List.mem_cons_self) h)

/-! ## Field endpoints -/

/-- **evenField** at `(g; g')`, the line of translation `t`. -/
def evenFieldT (t g g' : G) (Ml Mr Mc : Matrix (Fin n) (Fin n) K) : List (TMove K sd G) :=
  [.cap 0 (cfgL crd True t t Ml) t t, .mat 0 (cfgL crd True g' g Mr) g' g,
    .mat 1 (cfgL crd True g' g Mc) g' g]

/-- The moves of the even field are good. -/
theorem evenFieldT_good (t g g' : G) (Ml Mr Mc : Matrix (Fin n) (Fin n) K) :
    ∀ μ ∈ evenFieldT crd t g g' Ml Mr Mc, μ.Good crd := by
  intro μ hμ
  simp only [evenFieldT, List.mem_cons, List.not_mem_nil, or_false] at hμ
  rcases hμ with rfl | rfl | rfl <;> exact trLetter_cfgL crd _ _ _ _

/-- The moves of the even field are in range. -/
theorem evenFieldT_range (t g g' : G) (Ml Mr Mc : Matrix (Fin n) (Fin n) K) :
    InRange ((evenFieldT crd t g g' Ml Mr Mc).map TMove.toMove) 4 ∧
      widthOut ((evenFieldT crd t g g' Ml Mr Mc).map TMove.toMove) 4 = 2 := by
  simp [evenFieldT, TMove.toMove, InRange, MoveInRange, widthOut, widthAfter]

/-- **oddField** at `(g; g')`, the line of translation `t`: `A` becomes `X`. -/
def oddFieldT (t g g' : G) (Ml Mr Mc E : Matrix (Fin n) (Fin n) K) : List (TMove K sd G) :=
  [.cap 0 (cfgL crd True t t Ml) t t, .mat 0 (cfgL crd True g' g Mr) g' g,
    .mat 1 (cfgL crd True g' g Mc) g' g, .cup 1 (cfgL crd True g' g' E) g' g']

/-- The moves of the odd field are good. -/
theorem oddFieldT_good (t g g' : G) (Ml Mr Mc E : Matrix (Fin n) (Fin n) K) :
    ∀ μ ∈ oddFieldT crd t g g' Ml Mr Mc E, μ.Good crd := by
  intro μ hμ
  simp only [oddFieldT, List.mem_cons, List.not_mem_nil, or_false] at hμ
  rcases hμ with rfl | rfl | rfl | rfl <;> exact trLetter_cfgL crd _ _ _ _

/-- The moves of the odd field are in range. -/
theorem oddFieldT_range (t g g' : G) (Ml Mr Mc E : Matrix (Fin n) (Fin n) K) :
    InRange ((oddFieldT crd t g g' Ml Mr Mc E).map TMove.toMove) 4 ∧
      widthOut ((oddFieldT crd t g g' Ml Mr Mc E).map TMove.toMove) 4 = 4 := by
  simp [oddFieldT, TMove.toMove, InRange, MoveInRange, widthOut, widthAfter]

/-- **oddLeaf** at `g`, the line of translation `t`: the line and the `X` are capped. -/
def oddLeafT (t g : G) (Ml Emu Erc : Matrix (Fin n) (Fin n) K) : List (TMove K sd G) :=
  [.cap 0 (cfgL crd True t t Ml) t t, .cap 1 (cfgL crd True g g Emu) g g,
    .cap 0 (cfgL crd True g g Erc) g g]

/-- The moves of the odd leaf are good. -/
theorem oddLeafT_good (t g : G) (Ml Emu Erc : Matrix (Fin n) (Fin n) K) :
    ∀ μ ∈ oddLeafT crd t g Ml Emu Erc, μ.Good crd := by
  intro μ hμ
  simp only [oddLeafT, List.mem_cons, List.not_mem_nil, or_false] at hμ
  rcases hμ with rfl | rfl | rfl <;> exact trLetter_cfgL crd _ _ _ _

/-- The moves of the odd leaf are in range. -/
theorem oddLeafT_range (t g : G) (Ml Emu Erc : Matrix (Fin n) (Fin n) K) :
    InRange ((oddLeafT crd t g Ml Emu Erc).map TMove.toMove) 6 ∧
      widthOut ((oddLeafT crd t g Ml Emu Erc).map TMove.toMove) 6 = 0 := by
  simp [oddLeafT, TMove.toMove, InRange, MoveInRange, widthOut, widthAfter]

/-! ## Exchanges -/

/-- The crossings moving a line (two strands) past an `X` (four strands). -/
def exchCrosses : List (TMove K sd G) :=
  [.cross 1, .cross 0, .cross 2, .cross 1, .cross 3, .cross 2, .cross 4, .cross 3]

/-- **exch** at `(g; g')`, the line of translation `t`: the line strands cross the four strands of `X`, then one
letter on every strand, those of `X` from the grade `g` read before the exchange to the grade `g'` read after it,
those of the line at `t`. -/
def exchT (t g g' : G) (M : Fin 6 → Matrix (Fin n) (Fin n) K) : List (TMove K sd G) :=
  exchCrosses ++ [.mat 0 (cfgL crd True g' g (M 0)) g' g, .mat 1 (cfgL crd True g' g (M 1)) g' g,
    .mat 2 (cfgL crd True g' g (M 2)) g' g, .mat 3 (cfgL crd True g' g (M 3)) g' g,
    .mat 4 (cfgL crd True t t (M 4)) t t, .mat 5 (cfgL crd True t t (M 5)) t t]

/-- The moves of the exchange are good. -/
theorem exchT_good (t g g' : G) (M : Fin 6 → Matrix (Fin n) (Fin n) K) :
    ∀ μ ∈ exchT crd t g g' M, μ.Good crd := by
  intro μ hμ
  simp only [exchT, exchCrosses, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hμ
  rcases hμ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | trivial
    | exact trLetter_cfgL crd _ _ _ _

/-- The moves of the exchange are in range. -/
theorem exchT_range (t g g' : G) (M : Fin 6 → Matrix (Fin n) (Fin n) K) :
    InRange ((exchT crd t g g' M).map TMove.toMove) 6 ∧
      widthOut ((exchT crd t g g' M).map TMove.toMove) 6 = 6 := by
  simp [exchT, exchCrosses, TMove.toMove, InRange, MoveInRange, widthOut, widthAfter]

/-- The crossings exchanging two lines. -/
def swapCrosses : List (TMove K sd G) := [.cross 1, .cross 0, .cross 2, .cross 1]

/-- **swap**: the crossings, then a transition-preserving scalar letter. -/
def swapMoves (S : Matrix (Fin sd) (Fin sd) K) : List (Move K sd) :=
  (swapCrosses (G := G)).map TMove.toMove ++ [.mat 0 S]

/-- The swap moves are in range. -/
theorem swapMoves_range (S : Matrix (Fin sd) (Fin sd) K) :
    InRange (swapMoves (G := G) S) 4 ∧ widthOut (swapMoves (G := G) S) 4 = 4 := by
  simp [swapMoves, swapCrosses, TMove.toMove, InRange, MoveInRange, widthOut, widthAfter]

/-! ## Blocks -/

/-! ## Good moves of the configuration-free roles (item (a)) -/

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
