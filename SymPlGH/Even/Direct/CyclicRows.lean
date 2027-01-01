module

public import SymPlGH.Even.Direct.Seed.SeedEdgeSteps

/-!
# Rows of a map with alternating colours

Lemma 14.23: around a site of the public map the darts alternate between
black and white (the rotation changes the face colour). In the cyclic row of a site the black dart
after a black dart `p` is `rot (rot p)` (`filter_next`), and the row, read with a host ribbon
written at every black dart and the host ribbon read by the next black dart at every white dart,
is the list of the black darts each with the ribbon it reads and the ribbon it writes
(`alternating_read_row`). Also: the rotation of a map with vertex rows is injective, so a drawing with
labelled ports is a well-formed map (`Macro.toMap_wellFormed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.Rows

section Cyclic

variable {α β : Type} [DecidableEq α]

omit [DecidableEq α] in
/-- Filtering preserves rotations. -/
theorem isRotated_filter {l l' : List α} (h : l.IsRotated l') (f : α → Bool) :
    (l.filter f).IsRotated (l'.filter f) := by
  obtain ⟨n,rfl⟩ := h
  rw [List.rotate_eq_drop_append_take_mod]
  conv_lhs => rw [← List.take_append_drop (n % l.length) l]
  rw [List.filter_append,List.filter_append]
  exact List.isRotated_append

/-- The last entry with default of `e :: ds` is the last entry of `ds` with default `e`. -/
theorem getLast?_cons_getD {γ : Type} (e prev : γ) (ds : List γ) :
    ((e :: ds).getLast?).getD prev = (ds.getLast?).getD e := by
  cases ds with
  | nil => simp
  | cons a as =>
      rw [List.getLast?_cons_cons,List.getLast?_eq_some_getLast (List.cons_ne_nil a as)]
      rfl

variable {row : List α} {r : α → α}

/-- In a cyclic row the dart after `x` is `r x`. -/
theorem next_of_rotated (nd : row.Nodup) (fol : ∀ d ∈ row, row.formPerm d = r d) {x y : α} {l : List α}
    (h : row.IsRotated (x :: y :: l)) : r x = y := by
  have hx : x ∈ row := h.mem_iff.mpr List.mem_cons_self
  rw [← fol x hx,List.formPerm_eq_of_isRotated nd h]
  exact List.formPerm_apply_head x y l (h.nodup_iff.mp nd)

/-- Consecutive entries of a list rotated from a row are consecutive under the rotation. -/
theorem consec_of_rotated (nd : row.Nodup) (fol : ∀ d ∈ row, row.formPerm d = r d) {l : List α}
    (h : row.IsRotated l) (A : List α) (x y : α) (B : List α) (hs : l = A ++ x :: y :: B) : r x = y := by
  refine next_of_rotated nd fol (l := B ++ A) (h.trans ?_)
  rw [hs]
  have := List.isRotated_append (l := A) (l' := x :: y :: B)
  simpa using this

variable (col : α → Bool) (alt : ∀ d, col (r d) = !col d)

omit [DecidableEq α] in
include alt in
/-- The reading along a chain of darts that alternates in colour, from a black dart to the dart
before a black dart. -/
theorem chain_read (e g H : α → β) (eb : ∀ d, col d = true → e d = H d) (ew : ∀ d, col d = false → e d = g (r d)) :
    ∀ (b : α) (l : List α), (∀ A x y B, b :: l = A ++ x :: y :: B → r x = y) → col b = true →
      col (r ((l.getLast?).getD b)) = true →
      g b :: (b :: l).map e = ((b :: l).filter col).flatMap (fun d => [g d,H d]) ++ [g (r ((l.getLast?).getD b))]
  | b, [], _, cb, cl => by simp [alt,cb] at cl
  | b, [w], hc, cb, _ => by
      have rb : r b = w := hc [] b w [] rfl
      have cw : col w = false := by rw [← rb,alt,cb]; rfl
      simp [eb b cb,ew w cw,cb,cw]
  | b, w :: c :: rest, hc, cb, cl => by
      have rb : r b = w := hc [] b w (c :: rest) rfl
      have rw' : r w = c := hc [b] w c rest rfl
      have cw : col w = false := by rw [← rb,alt,cb]; rfl
      have cc : col c = true := by rw [← rw',alt,cw]; rfl
      have last : ((w :: c :: rest).getLast?).getD b = (rest.getLast?).getD c := by
        rw [getLast?_cons_getD,getLast?_cons_getD]
      rw [last] at cl ⊢
      have ih := chain_read e g H eb ew c rest (fun A x y B h => hc (b :: w :: A) x y B (by simp [h])) cc cl
      simp only [List.map_cons] at ih ⊢
      rw [eb b cb,ew w cw,rw',ih]
      simp [List.filter_cons,cb,cw]

include alt in
/-- **The reading of a cyclic row with alternating colours**: black darts read as the ribbon they
write (`H`), white darts as the ribbon read by the next black dart (`g (r w)`); the row reads as
the black darts in order, each with the ribbon it reads and the ribbon it writes. -/
theorem alternating_read_row (nd : row.Nodup) (fol : ∀ d ∈ row, row.formPerm d = r d) (e g H : α → β)
    (eb : ∀ d, col d = true → e d = H d) (ew : ∀ d, col d = false → e d = g (r d)) {p : α} (hp : p ∈ row)
    (cp : col p = true) : (row.map e).IsRotated ((row.filter col).flatMap fun d => [g d,H d]) := by
  obtain ⟨l,hrot⟩ := rotated_of_mem hp
  have hc : ∀ A x y B, p :: l = A ++ x :: y :: B → r x = y := consec_of_rotated nd fol hrot
  have rz : r ((l.getLast?).getD p) = p := by
    cases l with
    | nil =>
        have h1 := fol p hp
        rw [List.formPerm_eq_of_isRotated nd hrot,List.formPerm_singleton] at h1
        simpa using h1.symm
    | cons w l' =>
        have split : p :: w :: l' = (p :: (w :: l').dropLast) ++ [(w :: l').getLast (List.cons_ne_nil w l')] := by
          rw [List.cons_append,List.dropLast_append_getLast]
        have hz : ((w :: l').getLast?).getD p = (w :: l').getLast (List.cons_ne_nil w l') := by
          rw [List.getLast?_eq_some_getLast (List.cons_ne_nil w l')]; rfl
        rw [hz]
        refine next_of_rotated nd fol (l := (w :: l').dropLast) (hrot.trans ?_)
        rw [split]
        exact rotated_last _ _
  have ch := chain_read col alt e g H eb ew p l hc cp (by rw [rz]; exact cp)
  rw [rz] at ch
  have hX : ((p :: l).filter col).flatMap (fun d => [g d,H d]) =
      g p :: H p :: ((l.filter col).flatMap fun d => [g d,H d]) := by
    simp [cp]
  rw [hX] at ch
  have ch' : (p :: l).map e = H p :: (((l.filter col).flatMap fun d => [g d,H d]) ++ [g p]) := by
    simpa using ch
  refine (hrot.map e).trans ?_
  refine List.IsRotated.trans ?_ (isRotated_flatMap (isRotated_filter hrot col) _).symm
  rw [ch',hX]
  exact rotated_last (H p :: ((l.filter col).flatMap fun d => [g d,H d])) (g p)

include alt in
/-- **The black dart after a black dart** `p` in a cyclic row with alternating colours is
`r (r p)`. -/
theorem filter_next (nd : row.Nodup) (fol : ∀ d ∈ row, row.formPerm d = r d) {p : α} (hp : p ∈ row)
    (cp : col p = true) : ∃ m, (row.filter col).IsRotated (p :: m) ∧ m.headD p = r (r p) := by
  obtain ⟨l,hrot⟩ := rotated_of_mem hp
  suffices h : ∃ m, ((p :: l).filter col).IsRotated (p :: m) ∧ m.headD p = r (r p) by
    obtain ⟨m,hm1,hm2⟩ := h
    exact ⟨m,(isRotated_filter hrot col).trans hm1,hm2⟩
  match l, hrot with
  | [], hrot =>
      have h1 := fol p hp
      rw [List.formPerm_eq_of_isRotated nd hrot,List.formPerm_singleton] at h1
      have := alt p
      rw [← h1] at this
      simp [cp] at this
  | [w], hrot =>
      have rp : r p = w := next_of_rotated nd fol hrot
      have rw' : r w = p := next_of_rotated nd fol (l := []) (hrot.trans (rotated_first [w] p))
      have cw : col w = false := by rw [← rp,alt,cp]; rfl
      exact ⟨[],by simp [cp,cw],by simp [rp,rw']⟩
  | w :: c :: t, hrot =>
      have rp : r p = w := consec_of_rotated nd fol hrot [] p w (c :: t) rfl
      have rw' : r w = c := consec_of_rotated nd fol hrot [p] w c t rfl
      have cw : col w = false := by rw [← rp,alt,cp]; rfl
      have cc : col c = true := by rw [← rw',alt,cw]; rfl
      exact ⟨c :: t.filter col,by simp [cp,cw,cc]; exact List.IsRotated.refl _,by simp [rp,rw']⟩

end Cyclic

/-- Two rows of a list with distinct entries that share an entry are the same row. -/
theorem row_unique {α : Type} {x : α} : ∀ {L : List (List α)} {l₁ l₂ : List α}, L.flatten.Nodup → l₁ ∈ L → l₂ ∈ L →
    x ∈ l₁ → x ∈ l₂ → l₁ = l₂
  | [], _, _, _, h, _, _, _ => by simp at h
  | l :: L, l₁, l₂, nd, h₁, h₂, x₁, x₂ => by
      rw [List.flatten_cons,List.nodup_append] at nd
      rcases List.mem_cons.mp h₁ with e₁ | h₁' <;> rcases List.mem_cons.mp h₂ with e₂ | h₂'
      · rw [e₁,e₂]
      · subst e₁; exact absurd rfl (nd.2.2 x x₁ x (List.mem_flatten.mpr ⟨l₂,h₂',x₂⟩))
      · subst e₂; exact absurd rfl (nd.2.2 x x₂ x (List.mem_flatten.mpr ⟨l₁,h₁',x₁⟩))
      · exact row_unique nd.2.1 h₁' h₂' x₁ x₂

/-- **The rotation of a map with vertex rows is injective.** -/
theorem vertexRows_injective {α : Type} [DecidableEq α] {r : α → α} {rows : List (List α)}
    (hr : VertexRows r rows) : Function.Injective r := by
  intro a b hab
  obtain ⟨ra,hra,ha⟩ := List.mem_flatten.mp (hr.covers a)
  obtain ⟨rb,hrb,hb⟩ := List.mem_flatten.mp (hr.covers b)
  have fa := hr.follows ra hra a ha
  have fb := hr.follows rb hrb b hb
  have ma : r a ∈ ra := fa ▸ List.formPerm_apply_mem_of_mem ha
  have mb : r a ∈ rb := hab ▸ fb ▸ List.formPerm_apply_mem_of_mem hb
  have same : ra = rb := row_unique hr.nodup hra hrb ma mb
  subst same
  exact (List.formPerm ra).injective (fa.trans (hab.trans fb.symm))

/-- **A drawing with labelled ports is a well-formed map.** -/
theorem Macro.toMap_wellFormed (m : Macro) {lab : List (List (ℕ × Bool))} (h : m.PortLabels lab) :
    m.toMap.WellFormed := by
  obtain ⟨ℓ,inj,pair,_⟩ := m.portLabels_read h
  refine ⟨Finite.injective_iff_bijective.mp (vertexRows_injective (Macro.toMap_vertexRows m)),
    fun d => inj (by rw [pair,pair]; simp),fun d h' => ?_⟩
  have := congrArg (fun d => (ℓ d).2) h'
  simp [pair] at this

end SymPlGH.Record.Direct
