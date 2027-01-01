module

public import SymPlGH.Even.Direct.RowsPlanar
public import SymPlGH.Even.Direct.CyclicRows
public import SymPlGH.Even.Direct.RecordInterface

/-!
# Dissolving a region of a plane drawing

Lemma 14.23 (every writer replaces a region of the drawing by a plane gadget, so
the drawing stays plane). A drawing is plane exactly when its port label rows are plane rows
(`Macro.isPlanar_iff_rowsPlanar`); every well-formed drawing has port labels, the end of a ribbon being its first or
second occurrence (`Macro.canonLabels`). On plane rows, a vertex whose row begins with two ports `a`, `b` dissolves:
the edge of `b` is contracted into the vertex at its other end, which reads `a` in its place
(`RowsPlanar.dissolve`, `RowsPlanar.dissolve_last`). Relabelling the rows injectively keeps plane rows
(`RowsPlanar.map`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Source.MapCode

open SymPlGH.Source.Rows SymPlGH.Source.Permutation

variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
/-- **Relabelling plane rows**: a relabelling injective on the labels of the rows and compatible with the pairings
keeps plane rows. -/
theorem RowsPlanar.map {β : Type} [DecidableEq β] {p : α → α} {q : β → β} {rows : List (List α)}
    (h : RowsPlanar p rows) (f : α → β) (inj : ∀ x ∈ rows.flatten, ∀ y ∈ rows.flatten, f x = f y → x = y)
    (comm : ∀ x ∈ rows.flatten, f (p x) = q (f x)) : RowsPlanar q (rows.map (List.map f)) := by
  obtain ⟨M,ℓ,crows,planar,injℓ,pair,hr,hc⟩ := h
  have mem : ∀ d, ℓ d ∈ rows.flatten := fun d => by
    rw [← hc,← List.map_flatten]; exact List.mem_map_of_mem (hr.covers d)
  refine ⟨M,f ∘ ℓ,crows,planar,fun a b e => injℓ (inj _ (mem a) _ (mem b) e),fun d => ?_,hr,?_⟩
  · simp only [Function.comp_apply,pair]; exact comm _ (mem d)
  · rw [← hc]; simp [List.map_map]

/-- Plane rows stay plane under a reordering of the rows. -/
theorem RowsPlanar.perm {p : α → α} {rows rows' : List (List α)} (h : RowsPlanar p rows)
    (hp : rows.Perm rows') : RowsPlanar p rows' :=
  h.steps (LabelSteps.perm rows rows' rows' hp (LabelSteps.refl _))

/-- **Dissolving a vertex, last pair**: a vertex with the two ports `a`, `b`; the edge of `b` contracts into the
vertex at its other end, which reads `a` in its place. -/
theorem RowsPlanar.dissolve_last {p : α → α} {a b : α} {right : List α} {rest : List (List α)}
    (h : RowsPlanar p ([a,b] :: (p b :: right) :: rest)) : RowsPlanar p ((a :: right) :: rest) := by
  have r : [a,b].IsRotated [b,a] := ⟨1,rfl⟩
  exact h.steps (LabelSteps.rotate _ _ _ _ r (LabelSteps.contract b [a] right rest _ (LabelSteps.refl _)))

/-- Plane rows stay plane when the first row is rotated. -/
theorem RowsPlanar.rotateHead {p : α → α} {row row' : List α} {rest : List (List α)} (h : RowsPlanar p (row :: rest))
    (hr : row.IsRotated row') : RowsPlanar p (row' :: rest) :=
  h.steps (LabelSteps.rotate _ _ _ _ hr (LabelSteps.refl _))

omit [DecidableEq α] in
/-- The labels of plane rows are distinct. -/
theorem RowsPlanar.nodup {p : α → α} {rows : List (List α)} (h : RowsPlanar p rows) : rows.flatten.Nodup := by
  obtain ⟨M,ℓ,crows,_,inj,_,hr,hc⟩ := h
  rw [← hc,← List.map_flatten]
  exact hr.nodup.map inj

omit [DecidableEq α] in
/-- The labels of plane rows are closed under the pairing. -/
theorem RowsPlanar.mate {p : α → α} {rows : List (List α)} (h : RowsPlanar p rows) :
    ∀ x ∈ rows.flatten, p x ∈ rows.flatten := by
  obtain ⟨M,ℓ,crows,_,inj,pair,hr,hc⟩ := h
  intro x hx
  rw [← hc,← List.map_flatten] at hx ⊢
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp hx
  rw [← pair]
  exact List.mem_map_of_mem (hr.covers _)

/-- **Dissolving the last two ports of a vertex into a row anywhere**: the edge of `b` contracts into the vertex at
its other end, which reads `a` at the place of the other end of `b`. -/
theorem RowsPlanar.dissolve_last_in {p : α → α} {a b : α} {left right : List α} {before after : List (List α)}
    (h : RowsPlanar p ([a,b] :: (before ++ (left ++ p b :: right) :: after))) :
    RowsPlanar p (before ++ (left ++ a :: right) :: after) := by
  have h₁ : RowsPlanar p ((left ++ p b :: right) :: [a,b] :: (before ++ after)) :=
    h.perm (by
      refine (List.Perm.cons _ List.perm_middle).trans ?_
      exact List.Perm.swap _ _ _)
  have h₂ : RowsPlanar p ((p b :: (right ++ left)) :: [a,b] :: (before ++ after)) :=
    h₁.rotateHead (by simpa using (List.isRotated_append (l := left) (l' := p b :: right)))
  have h₃ : RowsPlanar p ([a,b] :: (p b :: (right ++ left)) :: (before ++ after)) := h₂.perm (List.Perm.swap _ _ _)
  have h₄ := h₃.dissolve_last
  have h₅ : RowsPlanar p ((left ++ a :: right) :: (before ++ after)) :=
    h₄.rotateHead (by simpa using (List.isRotated_append (l := a :: right) (l' := left)))
  exact h₅.perm List.perm_middle.symm

/-- **Dissolving two consecutive ports of a vertex into a row anywhere**: the vertex splits off `[a, b]`, and the edge
of `b` contracts into the vertex at its other end, which reads `a` at the place of the other end of `b`. -/
theorem RowsPlanar.dissolve_in {p : α → α} {a b : α} {L left right : List α} {before after : List (List α)}
    (h : RowsPlanar p ((a :: b :: L) :: (before ++ (left ++ p b :: right) :: after))) (hL : L ≠ []) :
    RowsPlanar p (L :: (before ++ (left ++ a :: right) :: after)) := by
  have s : RowsPlanar p ([a,b] :: L :: (before ++ (left ++ p b :: right) :: after)) :=
    RowsPlanar.split (L := [a,b]) (R := L) (show RowsPlanar p (([a,b] ++ L) :: _) from h) (by simp) hL
  have s' : RowsPlanar p ([a,b] :: ((L :: before) ++ (left ++ p b :: right) :: after)) := s
  have d := s'.dissolve_last_in
  exact d

end SymPlGH.Source.MapCode

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode

/-- The pairing of port labels: the other end of a ribbon. -/
def flipEnd' (x : ℕ × Bool) : ℕ × Bool := (x.1,!x.2)

/-- **A drawing is plane exactly when its port label rows are plane rows** (Lemma 14.23). -/
theorem Macro.isPlanar_iff_rowsPlanar (m : Macro) {lab : List (List (ℕ × Bool))} (h : m.PortLabels lab) :
    m.toMap.IsPlanar ↔ RowsPlanar flipEnd' lab := by
  obtain ⟨ℓ,inj,pair,rows⟩ := m.portLabels_read h
  constructor
  · intro planar
    rw [← rows]
    exact rowsPlanar_of_map flipEnd' m.toMap planar ℓ inj pair (Macro.toMap_vertexRows m)
  · intro hr
    exact hr.isPlanar m.toMap ℓ inj pair (Macro.toMap_vertexRows m) rows

/-! ## The canonical port labels of a well-formed drawing -/

/-- Label the ports in order: a ribbon's first port is `false`, its second `true`. -/
def labelPorts : List ℕ → List (ℕ × Bool) → List (ℕ × Bool)
  | _, [] => []
  | seen, p :: ps => (p.1,decide (p.1 ∈ seen)) :: labelPorts (p.1 :: seen) ps

/-- The canonical label rows of the nodes of a drawing. -/
def labelRows : List ℕ → List MacroVertex → List (List (ℕ × Bool))
  | _, [] => []
  | seen, v :: vs => labelPorts seen v.2 :: labelRows ((v.2.map Prod.fst).reverse ++ seen) vs

/-- Labelling concatenated ports labels the two parts in order. -/
theorem labelPorts_append (seen : List ℕ) : ∀ (ps qs : List (ℕ × Bool)),
    labelPorts seen (ps ++ qs) = labelPorts seen ps ++ labelPorts ((ps.map Prod.fst).reverse ++ seen) qs
  | [], _ => rfl
  | p :: ps, qs => by
      simp only [List.cons_append,labelPorts,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
        List.nil_append]
      rw [labelPorts_append (p.1 :: seen) ps qs]

/-- The flattened row labels are the labels of the flattened ports. -/
theorem labelRows_flatten : ∀ (seen : List ℕ) (vs : List MacroVertex),
    (labelRows seen vs).flatten = labelPorts seen (vs.flatMap Prod.snd)
  | _, [] => rfl
  | seen, v :: vs => by
      simp only [labelRows,List.flatten_cons,List.flatMap_cons]
      rw [labelPorts_append,labelRows_flatten]

/-- Labelling ports keeps their names. -/
theorem labelPorts_fst : ∀ (seen : List ℕ) (ps : List (ℕ × Bool)), (labelPorts seen ps).map Prod.fst = ps.map Prod.fst
  | _, [] => rfl
  | seen, p :: ps => by simp only [labelPorts,List.map_cons,labelPorts_fst (p.1 :: seen) ps]

/-- The names of the row labels are the names of the ports of the nodes. -/
theorem labelRows_names : ∀ (seen : List ℕ) (vs : List MacroVertex),
    (labelRows seen vs).map (List.map Prod.fst) = vs.map fun v => v.2.map Prod.fst
  | _, [] => rfl
  | seen, v :: vs => by simp only [labelRows,List.map_cons,labelPorts_fst,labelRows_names]

/-- The labels of a ribbon `e` along a port list: a `false` label at its first port (if it is not seen before) and
`true` labels at the others. -/
theorem count_labelPorts (e : ℕ) : ∀ (seen : List ℕ) (ps : List (ℕ × Bool)),
    (labelPorts seen ps).count (e,false) = (if e ∈ seen then 0 else min 1 ((ps.map Prod.fst).count e)) ∧
    (labelPorts seen ps).count (e,true) =
      (ps.map Prod.fst).count e - (if e ∈ seen then 0 else min 1 ((ps.map Prod.fst).count e))
  | seen, [] => by simp [labelPorts]
  | seen, p :: ps => by
      obtain ⟨ih₁,ih₂⟩ := count_labelPorts e (p.1 :: seen) ps
      simp only [labelPorts,List.count_cons,List.map_cons,ih₁,ih₂,List.mem_cons]
      by_cases hp : p.1 = e
      · subst hp
        by_cases hs : p.1 ∈ seen <;> simp [hs]
      · have : (p.1,decide (p.1 ∈ seen)) ≠ (e,false) := fun h => hp (congrArg Prod.fst h)
        have : (p.1,decide (p.1 ∈ seen)) ≠ (e,true) := fun h => hp (congrArg Prod.fst h)
        have hne : e ≠ p.1 := fun h => hp h.symm
        by_cases hs : e ∈ seen <;> simp_all

/-- **The canonical port labels of a well-formed drawing** (every ribbon has exactly two ports). -/
theorem Macro.portLabels_canon (m : Macro) (wf : m.WellFormed) : m.PortLabels (labelRows [] m.2.2) := by
  have names := labelRows_names [] m.2.2
  have flat := labelRows_flatten [] m.2.2
  have ports_in : ∀ e, e ∈ (m.2.2.flatMap Prod.snd).map Prod.fst → e ∈ m.ribbonNames := by
    intro e he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    obtain ⟨v,hv,hpv⟩ := List.mem_flatMap.mp hp
    exact wf.ports v hv p hpv
  have two : ∀ e ∈ (m.2.2.flatMap Prod.snd).map Prod.fst, ((m.2.2.flatMap Prod.snd).map Prod.fst).count e = 2 := by
    intro e he
    have := wf.twice e (ports_in e he)
    rwa [show (m.2.2.flatMap fun v => v.2.map Prod.fst) = (m.2.2.flatMap Prod.snd).map Prod.fst by
      rw [List.map_flatMap]] at this
  refine ⟨names,?_,?_⟩
  · rw [flat]
    refine List.nodup_iff_count_le_one.mpr fun x => ?_
    obtain ⟨e,b⟩ := x
    obtain ⟨c₁,c₂⟩ := count_labelPorts e [] (m.2.2.flatMap Prod.snd)
    simp only [List.not_mem_nil,ite_false] at c₁ c₂
    by_cases he : e ∈ (m.2.2.flatMap Prod.snd).map Prod.fst
    · have := two e he
      cases b <;> simp only [c₁,c₂,this] <;> omega
    · have : ((m.2.2.flatMap Prod.snd).map Prod.fst).count e = 0 := List.count_eq_zero.mpr he
      cases b <;> simp only [c₁,c₂,this] <;> omega
  · intro r b hrb
    rw [flat] at hrb ⊢
    have he : r ∈ (m.2.2.flatMap Prod.snd).map Prod.fst := by
      rw [← labelPorts_fst []]; exact List.mem_map_of_mem hrb (f := Prod.fst)
    have := two r he
    obtain ⟨c₁,c₂⟩ := count_labelPorts r [] (m.2.2.flatMap Prod.snd)
    simp only [List.not_mem_nil,ite_false,this] at c₁ c₂
    refine List.count_pos_iff.mp ?_
    cases b <;> simp only [Bool.not_false,Bool.not_true,c₁,c₂] <;> omega

end SymPlGH.Record.Direct
