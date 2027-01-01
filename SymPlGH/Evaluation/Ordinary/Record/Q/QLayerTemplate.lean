module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QBitLocal
public import SymPlGH.Evaluation.Ordinary.Record.Strands.RefExpressions
public import SymPlGH.Evaluation.Ordinary.Record.WitnessValues

/-!
# The Q template of an expression from its layers

See Lemma 17.27. The strand program of an expression lists its occurrences in one order: the layers of the
expression (`PExpr.layers`), each with its slot, its letter position on the current word and its atom, and the
occurrences are numbered in this order (`PExpr.occEquiv`). The Q template of a list of layers (`qLayerEntries`) lists
the flagged local entries of the atom of every layer, shifted by its slot, with the number of the layer as its
occurrence. At two tuples and a list of codes, its instantiated moves are the strand program of the expression coded
at every occurrence by the code at its number (`qLayerEntries_flatten`), so the strand value is the value of the coded
expression when the coded atoms are in ribbon form with homogeneous moves (`strandValue_qLayerEntries`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record PlanarCounting.Statement LabelProp Strand

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)}

namespace LabelProp

/-- The number of occurrences of an expression. -/
def PExpr.occCount : ∀ {u v : List (Fin n)}, PExpr A inp out u v → ℕ
  | _, _, .atom _ => 1
  | _, _, .id _ => 0
  | _, _, .comp f g => PExpr.occCount f + PExpr.occCount g
  | _, _, .tensor f g => PExpr.occCount f + PExpr.occCount g

/-- **The numbering of the occurrences in the order of the strand program.** -/
def PExpr.occEquiv : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v), POcc e ≃ Fin (PExpr.occCount e)
  | _, _, .atom _ => Equiv.ofUnique Unit (Fin 1)
  | _, _, .id _ => Equiv.equivOfIsEmpty Empty (Fin 0)
  | _, _, .comp f g => (Equiv.sumCongr (PExpr.occEquiv f) (PExpr.occEquiv g)).trans finSumFinEquiv
  | _, _, .tensor f g => (Equiv.sumCongr (PExpr.occEquiv f) (PExpr.occEquiv g)).trans finSumFinEquiv

/-- **The layers of an expression**: for every occurrence in the order of the strand program, its slot, its letter
position on the current word and its atom. -/
def PExpr.layers (s : Fin n → ℕ) : ∀ {u v : List (Fin n)}, PExpr A inp out u v → List (ℕ × ℕ × A)
  | _, _, .atom a => [(0, 0, a)]
  | _, _, .id _ => []
  | _, _, .comp f g => PExpr.layers s f ++ PExpr.layers s g
  | _, _, .tensor (v := v) f g => PExpr.layers s f ++
      (PExpr.layers s g).map fun l => (strandLen s v + l.1, v.length + l.2.1, l.2.2)

/-- The layers of an expression have one entry per occurrence. -/
theorem PExpr.length_layers (s : Fin n → ℕ) : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v),
    (PExpr.layers s e).length = PExpr.occCount e
  | _, _, .atom _ => rfl
  | _, _, .id _ => rfl
  | _, _, .comp f g => by simp [PExpr.layers, PExpr.occCount, PExpr.length_layers s f, PExpr.length_layers s g]
  | _, _, .tensor f g => by simp [PExpr.layers, PExpr.occCount, PExpr.length_layers s f, PExpr.length_layers s g]

end LabelProp

namespace Strand

variable {m : ℕ} {E : Type} (shiftE : ℕ → E → E)

/-- **The coded instantiation of a flagged entry**: the move code of its entry, with the letter replaced by its coded
variant at the code of its occurrence when it is flagged. -/
def qCodeInst (inst : E → MoveCode m) (codeLetter : Fin m → Fin 4 → Fin m) (cs : List (Fin 4))
    (q : E × (Bool × ℕ)) : MoveCode m :=
  let c := inst q.1
  if q.2.1 then (c.1, c.2.1, codeLetter c.2.2.1 (cs.getD q.2.2 0), c.2.2.2) else c

/-- **The Q template entries of a list of layers**: the flagged local entries of the atom of every layer, shifted by
its slot, with the number of the layer, counted from `base`, as occurrence. -/
def qLayerEntries (atomQ : A → List (E × Bool)) : List (ℕ × ℕ × A) → ℕ → List (E × (Bool × ℕ))
  | [], _ => []
  | l :: Ls, base => (atomQ l.2.2).map (fun tb => (shiftE l.1 tb.1, (tb.2, base))) ++
      qLayerEntries atomQ Ls (base + 1)

variable (atomQ : A → List (E × Bool))

/-- The layer entries of a concatenation. -/
theorem qLayerEntries_append : ∀ (L₁ L₂ : List (ℕ × ℕ × A)) (base : ℕ),
    qLayerEntries shiftE atomQ (L₁ ++ L₂) base =
      qLayerEntries shiftE atomQ L₁ base ++ qLayerEntries shiftE atomQ L₂ (base + L₁.length)
  | [], _, _ => by simp [qLayerEntries]
  | l :: L₁, L₂, base => by
    simp only [List.cons_append, qLayerEntries, qLayerEntries_append L₁ L₂ (base + 1), List.append_assoc,
      List.length_cons]
    rw [show base + 1 + L₁.length = base + (L₁.length + 1) by omega]

/-- The layer entries of shifted layers. -/
theorem qLayerEntries_shift (hcomp : ∀ a b x, shiftE a (shiftE b x) = shiftE (a + b) x) (k p : ℕ) :
    ∀ (L : List (ℕ × ℕ × A)) (base : ℕ),
      qLayerEntries shiftE atomQ (L.map fun l => (k + l.1, p + l.2.1, l.2.2)) base =
        (qLayerEntries shiftE atomQ L base).map fun q => (shiftE k q.1, q.2)
  | [], _ => rfl
  | l :: L, base => by
    simp only [List.map_cons, qLayerEntries, qLayerEntries_shift hcomp k p L (base + 1), List.map_append,
      List.map_map]
    congr 1
    exact List.map_congr_left fun tb _ => by simp [hcomp]

variable (inst : E → MoveCode m) (codeLetter : Fin m → Fin 4 → Fin m)

/-- Instantiating a shifted entry gives the shifted code. -/
theorem qCodeInst_shift (hshift : ∀ k x, inst (shiftE k x) = shiftCode k (inst x)) (cs : List (Fin 4)) (k : ℕ)
    (q : E × (Bool × ℕ)) :
    qCodeInst inst codeLetter cs (shiftE k q.1, q.2) = shiftCode k (qCodeInst inst codeLetter cs q) := by
  obtain ⟨x, f, i⟩ := q
  simp only [qCodeInst, hshift]
  cases f <;> rfl

/-- The instantiated code at an index. -/
theorem qCodeInst_index (cs : List (Fin 4)) (x : E) (f : Bool) (i : ℕ) :
    qCodeInst inst codeLetter cs (x, (f, i)) = qCodeInst inst codeLetter [cs.getD i 0] (x, (f, 0)) := by
  cases f <;> rfl

variable {K : Type} [CommRing K] {sd : ℕ} [NeZero sd] (Tab : Fin m → Matrix (Fin sd) (Fin sd) K)

/-- **The program of a coded atom**: the moves of its flagged local entries, the flagged entry with the coded
letter. -/
def qAtomProg (aw : A × ZMod 4) : List (Move K sd) :=
  (atomQ aw.1).map fun tb => (codeMove Tab (qCodeInst inst codeLetter [(aw.2 : Fin 4)] (tb.1, (tb.2, 0)))).1

/-- The move of a shifted code, as a pair. -/
theorem codeMove_shiftCode_pair (k : ℕ) (μ : MoveCode m) :
    codeMove Tab (shiftCode k μ) = (shiftMove k (codeMove Tab μ).1, (codeMove Tab μ).2) := by
  obtain ⟨kind, i, a, sh⟩ := μ
  fin_cases kind <;> rfl

/-- The move of a shifted code is the shifted move. -/
theorem codeMove_shiftCode_fst (k : ℕ) (μ : MoveCode m) :
    (codeMove Tab (shiftCode k μ)).1 = shiftMove k (codeMove Tab μ).1 := by
  rw [codeMove_shiftCode_pair]

variable (s : Fin n → ℕ)

/-- **The instantiated Q template of the layers of an expression is the strand program of the coded expression**:
every occurrence takes the code at its number. -/
theorem qLayerEntries_flatten (hcomp : ∀ a b x, shiftE a (shiftE b x) = shiftE (a + b) x)
    (hshift : ∀ k x, inst (shiftE k x) = shiftCode k (inst x)) (cs : List (Fin 4)) :
    ∀ {u v : List (Fin n)} (e : PExpr A inp out u v) (base : ℕ),
      (qLayerEntries shiftE atomQ (PExpr.layers s e) base).map
          (fun q => (codeMove Tab (qCodeInst inst codeLetter cs q)).1) =
        PExpr.flatten s (qAtomProg atomQ inst codeLetter Tab)
          (PExpr.retag e fun k => ((cs.getD (base + PExpr.occEquiv e k) 0 : Fin 4) : ZMod 4))
  | _, _, .atom a, base => by
    simp only [PExpr.layers, qLayerEntries, List.append_nil, List.map_map, PExpr.retag, PExpr.flatten, qAtomProg]
    refine List.map_congr_left fun tb _ => ?_
    simp only [Function.comp]
    rw [qCodeInst_shift shiftE inst codeLetter hshift cs 0 (tb.1, (tb.2, base)), qCodeInst_index]
    have h0 : ∀ μ : MoveCode m, shiftCode 0 μ = μ := fun μ => by simp [shiftCode]
    rw [h0]
    rfl
  | _, _, .id _, _ => rfl
  | _, _, .comp f g, base => by
    rw [PExpr.layers, qLayerEntries_append, List.map_append, qLayerEntries_flatten hcomp hshift cs f base,
      PExpr.length_layers, qLayerEntries_flatten hcomp hshift cs g]
    refine congrArg₂ (· ++ ·) (congrArg _ (congrArg (PExpr.retag f) (funext fun k => ?_)))
      (congrArg _ (congrArg (PExpr.retag g) (funext fun k => ?_)))
    · rfl
    · simp only [Nat.add_assoc]
      rfl
  | _, _, .tensor (v := v) f g, base => by
    rw [PExpr.layers, qLayerEntries_append, qLayerEntries_shift shiftE atomQ hcomp, List.map_append, List.map_map,
      qLayerEntries_flatten hcomp hshift cs f base, PExpr.length_layers]
    have e2 : ((fun q => (codeMove Tab (qCodeInst inst codeLetter cs q)).1) ∘
        fun q : E × (Bool × ℕ) => (shiftE (strandLen s v) q.1, q.2)) =
        shiftMove (strandLen s v) ∘ fun q => (codeMove Tab (qCodeInst inst codeLetter cs q)).1 :=
      funext fun q => by
        simp only [Function.comp, qCodeInst_shift shiftE inst codeLetter hshift, codeMove_shiftCode_fst]
    rw [e2, ← List.map_map, qLayerEntries_flatten hcomp hshift cs g]
    refine congrArg₂ (· ++ ·) (congrArg _ (congrArg (PExpr.retag f) (funext fun k => ?_)))
      (congrArg (List.map _) (congrArg _ (congrArg (PExpr.retag g) (funext fun k => ?_))))
    · rfl
    · simp only [Nat.add_assoc]
      rfl

/-- Each layer entry comes from an atom of a layer. -/
theorem mem_qLayerEntries : ∀ (Ls : List (ℕ × ℕ × A)) (base : ℕ) (q : E × (Bool × ℕ)),
    q ∈ qLayerEntries shiftE atomQ Ls base →
      ∃ l ∈ Ls, ∃ tb ∈ atomQ l.2.2, ∃ i, q = (shiftE l.1 tb.1, (tb.2, i))
  | [], _, _, h => by simp [qLayerEntries] at h
  | l :: Ls, base, q, h => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨tb, htb, rfl⟩ := List.mem_map.1 h
      exact ⟨l, List.mem_cons_self, tb, htb, base, rfl⟩
    · obtain ⟨l', hl', tb, htb, i, rfl⟩ := mem_qLayerEntries Ls (base + 1) q h
      exact ⟨l', List.mem_cons_of_mem _ hl', tb, htb, i, rfl⟩

end Strand

open Strand

variable {m : ℕ} {E : Type} (shiftE : ℕ → E → E) (atomQ : A → List (E × Bool)) (inst : E → MoveCode m)
  (codeLetter : Fin m → Fin 4 → Fin m) (s : Fin n → ℕ)
  (L : ExactFieldPresentation) {sd : ℕ} [NeZero sd] (par : Fin sd → ZMod 2)
  (Tab : Fin m → Matrix (Fin sd) (Fin sd) L.K)

set_option backward.isDefEq.respectTransparency false in
/-- **The strand value of the Q template of the layers of a closed expression** at a list of codes is the value of
the expression coded at every occurrence by the code at its number, when the coded atoms are in ribbon form (`hR`)
with homogeneous moves (`hH`). -/
theorem strandValue_qLayerEntries (hcomp : ∀ a b x, shiftE a (shiftE b x) = shiftE (a + b) x)
    (hshift : ∀ k x, inst (shiftE k x) = shiftCode k (inst x)) (cs : List (Fin 4))
    (Mc : ∀ aw : A × ZMod 4, Matrix (WordIdx (strandDim (d := sd) s) (out aw.1))
      (WordIdx (strandDim (d := sd) s) (inp aw.1)) L.K)
    (hR : AtomForm par s Mc (qAtomProg atomQ inst codeLetter Tab))
    (hH : ∀ a (c : Fin 4), ∀ tb ∈ atomQ a,
      MoveHomog par (codeMove Tab (qCodeInst inst codeLetter [c] (tb.1, (tb.2, 0)))))
    (e : PExpr A inp out [] []) :
    (strandValueProgram L par Tab).run
        ((qLayerEntries shiftE atomQ (PExpr.layers s e) 0).map (qCodeInst inst codeLetter cs)) =
      PExpr.value (strandDim (d := sd) s) Mc
        (PExpr.retag e fun k => ((cs.getD (PExpr.occEquiv e k) 0 : Fin 4) : ZMod 4)) () () := by
  have hf := qLayerEntries_flatten shiftE atomQ inst codeLetter Tab s hcomp hshift cs e 0
  simp only [Nat.zero_add] at hf
  have e1 : ((((qLayerEntries shiftE atomQ (PExpr.layers s e) 0).map (qCodeInst inst codeLetter cs)).map
      MoveCode.decode).map fun μ => μ.1.toMove Tab) =
      (qLayerEntries shiftE atomQ (PExpr.layers s e) 0).map
        (fun q => (codeMove Tab (qCodeInst inst codeLetter cs q)).1) := by
    simp only [List.map_map]
    rfl
  obtain ⟨h1, h2, -⟩ := PExpr.flatten_spec par hR
    (PExpr.retag e fun k => ((cs.getD (PExpr.occEquiv e k) 0 : Fin 4) : ZMod 4))
  rw [strandValue_of_valid L par Tab _ (by rw [e1, hf]; exact h1) (by rw [e1, hf]; exact h2) (fun μ hμ => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hμ
    obtain ⟨l, -, tb, htb, i, rfl⟩ := mem_qLayerEntries shiftE atomQ _ 0 q hq
    change MoveHomog par (codeMove Tab (qCodeInst inst codeLetter cs (shiftE l.1 tb.1, (tb.2, i))))
    rw [qCodeInst_shift shiftE inst codeLetter hshift cs l.1 (tb.1, (tb.2, i)), codeMove_shiftCode_pair,
      moveHomog_shiftMove L par, qCodeInst_index]
    exact hH _ _ tb htb), e1, hf]
  exact (PExpr.value_eq_strandValue par hR _).symm

end SymPlGH.Evaluation.Ordinary.TypedRecord
