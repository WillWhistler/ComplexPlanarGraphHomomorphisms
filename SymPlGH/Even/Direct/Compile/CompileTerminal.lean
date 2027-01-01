module

public import SymPlGH.Even.Direct.Compile.CompileEliminate
public import SymPlGH.Even.Direct.RecordPlanarValue

/-!
# The closed expression of a plane drawing

Lemmas 14.23 and 14.34: the nodes of a well-formed plane drawing, each read through an expression that
represents its tensor, are the initial state of the elimination: the ports are the two ends of every
ribbon (`ports_perm_bothEnds`), the rows are the vertex rows of the map of the drawing
(`planarRows_drawing`), and the value is `Z_prog` (`netState_drawing`). The elimination therefore
ends in a closed expression whose value is `Z_prog` (`closeNodes_drawing`).

The ribbon `e` is read at the address `ribbonAddr m e` of the word program of the drawing; the
expressions may use a longer word program `ws` extending it (split words, an address of the empty
word).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Source

/-- The nodes of a drawing, each read through an expression. -/
def drawingNodes {n : ℕ} {S : CouponSignature n} (m : Macro) (expr : MacroVertex → CExpr S) :
    List (List (ℕ × Bool) × CExpr S) :=
  m.2.2.map fun v => (v.2,expr v)

/-- The count of a ribbon among the first components counts its two ends. -/
theorem count_map_fst (e : ℕ) : ∀ P : List (ℕ × Bool), (P.map Prod.fst).count e = P.count (e,false) + P.count (e,true)
  | [] => rfl
  | q :: P => by
    obtain ⟨e',b⟩ := q
    simp only [List.map_cons, List.count_cons, count_map_fst e P]
    by_cases h : e' = e
    · subst h; cases b <;> simp <;> omega
    · simp [h]

/-- Each end of a ribbon occurs once among both ends when the ribbon is listed and not at all
otherwise. -/
theorem count_bothEnds {Rs : List ℕ} (nd : Rs.Nodup) (q : ℕ × Bool) :
    (bothEnds Rs).count q = if q.1 ∈ Rs then 1 else 0 := by
  have : (bothEnds Rs).Nodup := nodup_bothEnds nd
  by_cases h : q.1 ∈ Rs
  · simp only [h, ↓reduceIte]
    exact List.count_eq_one_of_mem this (mem_bothEnds.mpr h)
  · simp only [h, ↓reduceIte]
    rw [List.count_eq_zero]
    exact fun hq => h (mem_bothEnds.mp hq)

/-- **The ports of a well-formed drawing with opposite ends are the two ends of every ribbon.** -/
theorem ports_perm_bothEnds {m : Macro} (well : m.WellFormed) (opposite : m.OppositeEnds) :
    (m.2.2.flatMap Prod.snd).Perm (bothEnds m.ribbonNames) := by
  rw [List.perm_iff_count]
  intro q
  rw [count_bothEnds well.names]
  obtain ⟨e,b⟩ := q
  by_cases he : e ∈ m.ribbonNames
  · simp only [he, ↓reduceIte]
    have two := well.twice e he
    have hmap : (m.2.2.flatMap fun v => v.2.map Prod.fst) = (m.2.2.flatMap Prod.snd).map Prod.fst := by
      simp [List.map_flatMap]
    rw [hmap, count_map_fst] at two
    have f := List.count_pos_iff.mpr (opposite e he).1
    have t := List.count_pos_iff.mpr (opposite e he).2
    cases b <;> omega
  · simp only [he, ↓reduceIte]
    rw [List.count_eq_zero]
    intro hq
    obtain ⟨v,hv,hq⟩ := List.mem_flatMap.mp hq
    exact he (well.ports v hv _ hq)

/-- A successful lookup comes from an entry of the table. -/
theorem mem_of_lookup : ∀ {l : List (ℕ × ℕ)} {a b : ℕ}, l.lookup a = some b → (a,b) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (k,v) :: l, a, b, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hk
      simp only [Option.some.injEq] at h
      subst h
      simp only [beq_iff_eq] at hk
      subst hk
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup h)

/-- A key of the table has a value. -/
theorem lookup_isSome : ∀ {l : List (ℕ × ℕ)} {a : ℕ}, a ∈ l.map Prod.fst → ∃ b, l.lookup a = some b
  | [], _, h => by simp at h
  | (k,v) :: l, a, h => by
    simp only [List.lookup]
    split
    · exact ⟨v,rfl⟩
    · rename_i hk
      simp only [List.map_cons, List.mem_cons] at h
      rcases h with rfl | h
      · simp at hk
      · exact lookup_isSome h

/-- Pointwise equal images give equal mapped lists. -/
theorem map_eq_of_forall₂ {α β γ : Type} {f : α → γ} {g : β → γ} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ (fun a b => f a = g b) l₁ l₂ → l₁.map f = l₂.map g
  | _, _, List.Forall₂.nil => rfl
  | _, _, List.Forall₂.cons h t => by simp [h, map_eq_of_forall₂ t]

/-- **The rows of a well-formed plane drawing are the vertex rows of its map, labelled by the
ports.** -/
theorem planarRows_drawing {m : Macro} (well : m.WellFormed) (opposite : m.OppositeEnds)
    (plane : m.toMap.IsPlanar) : PlanarRows (m.2.2.map Prod.snd) := by
  have portsNodup : m.portList.Nodup := (ports_perm_bothEnds well opposite).nodup_iff.mpr (nodup_bothEnds well.names)
  have port_eq : ∀ d : Fin m.toMap.dartCount, m.dartPort d = m.portList[d.val]'(by
      rw [m.length_portList]; exact d.isLt) := by
    intro d
    unfold Macro.dartPort
    rw [List.getD_eq_getElem]
  have inj : Function.Injective m.dartPort := by
    intro a b h
    rw [port_eq, port_eq] at h
    exact Fin.ext ((List.Nodup.getElem_inj_iff portsNodup).mp h)
  have rows : m.2.2.map Prod.snd = m.nodeRows.map (List.map m.dartPort) :=
    (map_eq_of_forall₂ (List.Forall₂.flip m.nodeRows_ports |>.imp fun _ _ h => h.symm)).trans rfl
  refine ⟨m.toMap,m.dartPort,plane,inj,fun a => ?_,?_,?_⟩
  · have same := (m.network_labels well).paired a
    have ne : m.toMap.pairing a ≠ a := plane.1.2.2 a
    have pne : m.dartPort (m.toMap.pairing a) ≠ m.dartPort a := fun h => ne (inj h)
    change (m.dartPort a).1 = (m.dartPort (m.toMap.pairing a)).1 at same
    generalize m.dartPort a = P at same pne ⊢
    generalize m.dartPort (m.toMap.pairing a) = P' at same pne ⊢
    obtain ⟨e,b⟩ := P
    obtain ⟨e',b'⟩ := P'
    simp only at same
    subst same
    unfold mate
    cases b <;> cases b' <;> simp_all
  · intro r hr q hq
    rw [rows] at hr
    obtain ⟨row,_,rfl⟩ := List.mem_map.mp hr
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hq
    exact ⟨d,rfl⟩
  · rw [rows, List.map_map]
    have : (dartsOf m.dartPort ∘ List.map m.dartPort) = id := funext fun r => dartsOf_map inj r
    rw [this, List.map_id]
    exact m.nodeRows_vertexRows

section Value

variable {n : ℕ} {S : CouponSignature n} {dim : Fin n → ℕ} {K : Type} [CommRing K]
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K}
  {X : CompressedExpansion S} {ws : WordProgram} {e0 : ℕ}

end Value

end SymPlGH.Record.Direct
