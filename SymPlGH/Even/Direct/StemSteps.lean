module

public import SymPlGH.Even.Direct.StemLabels

/-!
# Contracting a stem on plane label rows

Lemmas 14.8 and 14.23. On plane label rows (labels `(ribbon, end)`,
pairing the other end), the stem of a corner contracts one node at a time. The current row `[x]` is the end of the
leg reached so far. A strip whose row carries the other end of `x` is contracted into it, and the two `Y` ports of the
strip dissolve: the edge of one of them contracts into the vertex at its other end, which reads the other `Y` port in
its place (`stripStep_root` for a strip read from the root side, `stripStep_away` for the other orientation). The
corner contracts last, and its two host ports dissolve in the same way (`corner_step`). Each step replaces one label
of the remaining rows (`substLabel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode

/-- Replace the label `t` by `s`. -/
def substLabel (t s : ℕ × Bool) (z : ℕ × Bool) : ℕ × Bool := if z = t then s else z

/-- Flipping an end twice gives it back. -/
theorem flipEnd'_flipEnd' (x : ℕ × Bool) : flipEnd' (flipEnd' x) = x := by
  obtain ⟨n,b⟩ := x; simp [flipEnd']

/-- Two distinct labels of one ribbon are its two ends. -/
theorem eq_flipEnd'_of_name {x u : ℕ × Bool} (name : u.1 = x.1) (ne : u ≠ x) : u = flipEnd' x := by
  obtain ⟨n,b⟩ := x; obtain ⟨n',b'⟩ := u
  simp only at name; subst name
  cases b <;> cases b' <;> simp_all [flipEnd']

/-- A label of the rows sits at one place. -/
theorem exists_split_of_mem {t : ℕ × Bool} {rows : List (List (ℕ × Bool))} (h : t ∈ rows.flatten) :
    ∃ before left right after, rows = before ++ (left ++ t :: right) :: after := by
  obtain ⟨row,hrow,ht⟩ := List.mem_flatten.mp h
  obtain ⟨before,after,rfl⟩ := List.append_of_mem hrow
  obtain ⟨left,right,rfl⟩ := List.append_of_mem ht
  exact ⟨before,left,right,after,rfl⟩

/-- Replacing a label that occurs once, at its place. -/
theorem map_substLabel (t s : ℕ × Bool) (before after : List (List (ℕ × Bool))) (left right : List (ℕ × Bool))
    (nd : (before ++ (left ++ t :: right) :: after).flatten.Nodup) :
    (before ++ (left ++ t :: right) :: after).map (List.map (substLabel t s)) = before ++ (left ++ s :: right) :: after := by
  have nd' : (before.flatten ++ (left ++ t :: right) ++ after.flatten).Nodup := by
    simpa [List.flatten_append,List.append_assoc] using nd
  have tB : t ∉ before.flatten := fun h => by
    have := List.nodup_append.mp (List.nodup_append.mp nd').1
    exact this.2.2 _ h _ (by simp) rfl
  have tA : t ∉ after.flatten := fun h => by
    have := List.nodup_append.mp nd'
    exact this.2.2 _ (by simp) _ h rfl
  have tLR : t ∉ left ∧ t ∉ right := by
    have := (List.nodup_append.mp (List.nodup_append.mp nd').1).2.1
    simp only [List.nodup_append,List.nodup_cons] at this
    exact ⟨fun h => this.2.2 _ h _ List.mem_cons_self rfl,this.2.1.1⟩
  have fix : ∀ (l : List (ℕ × Bool)), t ∉ l → l.map (substLabel t s) = l := fun l hl => by
    conv_rhs => rw [← List.map_id l]
    refine List.map_congr_left fun z hz => ?_
    have : z ≠ t := fun e => hl (e ▸ hz)
    simp [substLabel,this]
  have fixRows : ∀ (rs : List (List (ℕ × Bool))), t ∉ rs.flatten → rs.map (List.map (substLabel t s)) = rs := by
    intro rs hrs
    conv_rhs => rw [← List.map_id rs]
    refine List.map_congr_left fun l hl => ?_
    exact fix l fun h => hrs (List.mem_flatten.mpr ⟨l,hl,h⟩)
  simp only [List.map_append,List.map_cons,fixRows before tB,fixRows after tA,fix left tLR.1,fix right tLR.2,
    substLabel,ite_true]

/-- Dissolving two ports with the other end of the second anywhere in the remaining rows. -/
theorem rowsPlanar_dissolveSubst {a b : ℕ × Bool} {L : List (ℕ × Bool)} {rest : List (List (ℕ × Bool))}
    (h : RowsPlanar flipEnd' ((a :: b :: L) :: rest)) (hL : L ≠ []) (hb : flipEnd' b ∈ rest.flatten) :
    RowsPlanar flipEnd' (L :: rest.map (List.map (substLabel (flipEnd' b) a))) := by
  obtain ⟨before,left,right,after,rfl⟩ := exists_split_of_mem hb
  have nd := h.nodup
  have ndr : (before ++ (left ++ flipEnd' b :: right) :: after).flatten.Nodup := by
    rw [List.flatten_cons] at nd; exact (List.nodup_append.mp nd).2.1
  rw [map_substLabel _ _ _ _ _ _ ndr]
  exact h.dissolve_in hL

/-- Dissolving the last two ports with the other end of the second anywhere in the remaining rows. -/
theorem rowsPlanar_dissolveLastSubst {a b : ℕ × Bool} {rest : List (List (ℕ × Bool))}
    (h : RowsPlanar flipEnd' ([a,b] :: rest)) (hb : flipEnd' b ∈ rest.flatten) :
    RowsPlanar flipEnd' (rest.map (List.map (substLabel (flipEnd' b) a))) := by
  obtain ⟨before,left,right,after,rfl⟩ := exists_split_of_mem hb
  have nd := h.nodup
  have ndr : (before ++ (left ++ flipEnd' b :: right) :: after).flatten.Nodup := by
    rw [List.flatten_cons] at nd; exact (List.nodup_append.mp nd).2.1
  rw [map_substLabel _ _ _ _ _ _ ndr]
  exact h.dissolve_last_in

/-- **A strip read from the root side** (ports: leg from the root, `Y₁`, next leg, `Y₂`): it contracts into the
current leg end, and `Y₂` dissolves into `Y₁`. -/
theorem stripStep_root {x u₀ u₁ u₂ u₃ : ℕ × Bool} {rest : List (List (ℕ × Bool))}
    (h : RowsPlanar flipEnd' ([x] :: [u₀,u₁,u₂,u₃] :: rest)) (hu₀ : u₀ = flipEnd' x)
    (hpart : flipEnd' u₃ ∈ rest.flatten) :
    RowsPlanar flipEnd' ([u₂] :: rest.map (List.map (substLabel (flipEnd' u₃) u₁))) := by
  subst hu₀
  have c : RowsPlanar flipEnd' ([u₁,u₂,u₃] :: rest) :=
    h.steps (LabelSteps.contract x [] [u₁,u₂,u₃] rest _ (LabelSteps.refl _))
  have r : RowsPlanar flipEnd' ([u₃,u₁,u₂] :: rest) := c.rotateHead ⟨2,rfl⟩
  have ne : u₂ ≠ flipEnd' u₃ := by
    intro e
    have nd := r.nodup
    simp only [List.flatten_cons,List.cons_append,List.nodup_cons,List.mem_cons,List.mem_append,List.nil_append]
      at nd
    exact nd.2.2.1 (e ▸ hpart)
  have s : RowsPlanar flipEnd' ([u₃,u₁] :: [u₂] :: rest) :=
    RowsPlanar.split (L := [u₃,u₁]) (R := [u₂]) (show RowsPlanar flipEnd' (([u₃,u₁] ++ [u₂]) :: rest) from r)
      (by simp) (by simp)
  have s' : RowsPlanar flipEnd' ([u₁,u₃] :: [u₂] :: rest) := s.rotateHead ⟨1,rfl⟩
  have d := rowsPlanar_dissolveLastSubst s' (by simp [hpart])
  simpa [substLabel,ne] using d

/-- **A strip read away from the root** (ports: next leg, `Y₁`, leg from the root, `Y₂`): it contracts into the
current leg end, and `Y₂` dissolves into `Y₁`. -/
theorem stripStep_away {x u₀ u₁ u₂ u₃ : ℕ × Bool} {rest : List (List (ℕ × Bool))}
    (h : RowsPlanar flipEnd' ([x] :: [u₀,u₁,u₂,u₃] :: rest)) (hu₂ : u₂ = flipEnd' x)
    (hpart : flipEnd' u₃ ∈ rest.flatten) :
    RowsPlanar flipEnd' ([u₀] :: rest.map (List.map (substLabel (flipEnd' u₃) u₁))) := by
  subst hu₂
  have s₁ : RowsPlanar flipEnd' ([u₀,u₁,flipEnd' x,u₃] :: [x] :: rest) := h.perm (List.Perm.swap _ _ _)
  have s₂ : RowsPlanar flipEnd' ([flipEnd' x,u₃,u₀,u₁] :: [x] :: rest) := s₁.rotateHead ⟨2,rfl⟩
  have s₃ : RowsPlanar flipEnd' ([x] :: [flipEnd' x,u₃,u₀,u₁] :: rest) := s₂.perm (List.Perm.swap _ _ _)
  have c : RowsPlanar flipEnd' ([u₃,u₀,u₁] :: rest) :=
    s₃.steps (LabelSteps.contract x [] [u₃,u₀,u₁] rest _ (LabelSteps.refl _))
  have r : RowsPlanar flipEnd' ([u₁,u₃,u₀] :: rest) := c.rotateHead ⟨2,rfl⟩
  exact rowsPlanar_dissolveSubst r (by simp) hpart

/-- **The corner** (ports: leg, host in, host out): it contracts into the current leg end, and the host ribbon it
writes dissolves into the host ribbon it reads. -/
theorem corner_step {x c₀ c₁ c₂ : ℕ × Bool} {rest : List (List (ℕ × Bool))}
    (h : RowsPlanar flipEnd' ([x] :: [c₀,c₁,c₂] :: rest)) (hc₀ : c₀ = flipEnd' x)
    (hpart : flipEnd' c₂ ∈ rest.flatten) :
    RowsPlanar flipEnd' (rest.map (List.map (substLabel (flipEnd' c₂) c₁))) := by
  subst hc₀
  have c : RowsPlanar flipEnd' ([c₁,c₂] :: rest) :=
    h.steps (LabelSteps.contract x [] [c₁,c₂] rest _ (LabelSteps.refl _))
  exact rowsPlanar_dissolveLastSubst c hpart

end SymPlGH.Record.Direct
