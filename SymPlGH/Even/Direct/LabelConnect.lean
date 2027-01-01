module

public import SymPlGH.Even.Direct.LabelSteps
public import SymPlGH.Source.Map.MapComponentReachability

/-!
# Connectivity along row steps

Lemma 14.23: the nesting record of a drawing with one component is `[(0,none)]`, so a
writer needs the drawing to be connected. Connectivity is read on labelled rows: two labels are
linked when they lie in one row or one is the mate of the other (`LabelLink`), and the rows are
connected when any two labels are joined by links (`LabelConn`). Row steps that end at rows with
no empty row reflect connectivity (`LabelSteps.label_conn`): a contraction or a deleted loop never
empties a row then, and a deleted edge of a digon leaves both rows. The rows of a connected map
read through a labelling are connected (`labelConn_of_connected`), and a map whose labelled rows
are connected is connected (`connected_of_labelConn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Source.MapCode

open SymPlGH.Source.Rows

variable {α : Type} (p : α → α)

/-- Two labels lie in one row, or the second is the mate of the first. -/
def LabelLink (rows : List (List α)) (x y : α) : Prop := (∃ r ∈ rows, x ∈ r ∧ y ∈ r) ∨ y = p x

/-- Any two labels of the rows are joined by links. -/
def LabelConn (rows : List (List α)) : Prop :=
  ∀ x ∈ rows.flatten, ∀ y ∈ rows.flatten, Relation.EqvGen (LabelLink p rows) x y

variable {p}

/-- Label connectivity transfers from `L` to `E`. -/
theorem labelConn_of_sim {E L : List (List α)}
    (c1 : ∀ x y, LabelLink p L x y → Relation.EqvGen (LabelLink p E) x y)
    (c2 : ∀ x ∈ E.flatten, ∃ z ∈ L.flatten, Relation.EqvGen (LabelLink p E) x z) (h : LabelConn p L) :
    LabelConn p E := by
  intro x hx y hy
  obtain ⟨zx,hzx,ex⟩ := c2 x hx
  obtain ⟨zy,hzy,ey⟩ := c2 y hy
  have lift : ∀ a b, Relation.EqvGen (LabelLink p L) a b → Relation.EqvGen (LabelLink p E) a b := by
    intro a b hab
    induction hab with
    | rel a b h => exact c1 a b h
    | refl a => exact .refl a
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b c _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
  exact .trans _ _ _ ex (.trans _ _ _ (lift _ _ (h zx hzx zy hzy)) (.symm _ _ ey))

/-- Two darts of a row are linked. -/
theorem link_row {E : List (List α)} {r : List α} (hr : r ∈ E) {x y : α} (hx : x ∈ r) (hy : y ∈ r) :
    Relation.EqvGen (LabelLink p E) x y :=
  .rel _ _ (Or.inl ⟨r,hr,hx,hy⟩)

/-- A dart is linked to its image under `p`. -/
theorem link_mate (E : List (List α)) (x : α) : Relation.EqvGen (LabelLink p E) x (p x) :=
  .rel _ _ (Or.inr rfl)

/-- An empty row stays. -/
theorem LabelSteps.nil_mem [DecidableEq α] {rows r : List (List α)} (h : LabelSteps p rows r) : [] ∈ rows → [] ∈ r := by
  induction h with
  | refl => exact id
  | contract a left right rest r _ ih =>
      intro hm
      simp only [List.mem_cons,reduceCtorEq,false_or] at hm
      exact ih (List.mem_cons_of_mem _ hm)
  | loop a after rest r _ ih =>
      intro hm
      simp only [List.mem_cons,reduceCtorEq,false_or] at hm
      exact ih (List.mem_cons_of_mem _ hm)
  | digon x c L R rest r _ ih =>
      intro hm
      simp only [List.mem_cons,reduceCtorEq,false_or] at hm
      exact ih (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
  | perm rows rows' r hp _ ih => exact fun hm => ih (hp.mem_iff.mp hm)
  | rotate row row' rest r hr _ ih =>
      intro hm
      rcases List.mem_cons.mp hm with e | hm
      · subst e
        exact ih (by rw [List.isRotated_nil_iff.mp hr.symm]; exact List.mem_cons_self)
      · exact ih (List.mem_cons_of_mem _ hm)

/-- **Row steps reflect connectivity** when they end at rows with no empty row. -/
theorem LabelSteps.label_conn [DecidableEq α] {rows rowsF : List (List α)} (h : LabelSteps p rows rowsF)
    (ne : [] ∉ rowsF) (conn : LabelConn p rowsF) : LabelConn p rows := by
  induction h with
  | refl => exact conn
  | contract a left right rest r hs ih =>
      have nonempty : left ++ right ≠ [] := fun e => ne (hs.nil_mem (e ▸ List.mem_cons_self))
      refine labelConn_of_sim (fun x y hxy => ?_) (fun x hx => ?_) (ih ne conn)
      · rcases hxy with ⟨r',hr',hx,hy⟩ | rfl
        · rcases List.mem_cons.mp hr' with rfl | hr'
          · have side : ∀ z ∈ left ++ right, Relation.EqvGen (LabelLink p ((a :: left) :: (p a :: right) :: rest)) a z := by
              intro z hz
              rcases List.mem_append.mp hz with hz | hz
              · exact link_row List.mem_cons_self List.mem_cons_self (List.mem_cons_of_mem _ hz)
              · exact .trans _ _ _ (link_mate _ a)
                  (link_row (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self (List.mem_cons_of_mem _ hz))
            exact .trans _ _ _ (.symm _ _ (side x hx)) (side y hy)
          · exact link_row (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr')) hx hy
        · exact link_mate _ x
      · simp only [List.flatten_cons,List.mem_append,List.mem_cons] at hx
        rcases hx with (rfl | hx) | (rfl | hx) | hx
        · obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ nonempty
          refine ⟨z,List.mem_flatten.mpr ⟨_,List.mem_cons_self,hz⟩,?_⟩
          rcases List.mem_append.mp hz with hz | hz
          · exact link_row List.mem_cons_self List.mem_cons_self (List.mem_cons_of_mem _ hz)
          · exact .trans _ _ _ (link_mate _ _)
              (link_row (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self (List.mem_cons_of_mem _ hz))
        · exact ⟨x,by simp [hx],.refl _⟩
        · obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ nonempty
          refine ⟨z,List.mem_flatten.mpr ⟨_,List.mem_cons_self,hz⟩,?_⟩
          rcases List.mem_append.mp hz with hz | hz
          · exact .trans _ _ _ (.symm _ _ (link_mate _ a))
              (link_row List.mem_cons_self List.mem_cons_self (List.mem_cons_of_mem _ hz))
          · exact link_row (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self (List.mem_cons_of_mem _ hz)
        · exact ⟨x,by simp [hx],.refl _⟩
        · exact ⟨x,by simp [hx],.refl _⟩
  | loop a after rest r hs ih =>
      have nonempty : after ≠ [] := fun e => ne (hs.nil_mem (e ▸ List.mem_cons_self))
      refine labelConn_of_sim (fun x y hxy => ?_) (fun x hx => ?_) (ih ne conn)
      · rcases hxy with ⟨r',hr',hx,hy⟩ | rfl
        · rcases List.mem_cons.mp hr' with rfl | hr'
          · exact link_row List.mem_cons_self (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))
          · exact link_row (List.mem_cons_of_mem _ hr') hx hy
        · exact link_mate _ x
      · obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ nonempty
        simp only [List.flatten_cons,List.mem_append,List.mem_cons] at hx
        rcases hx with (rfl | rfl | hx) | hx
        · exact ⟨z,by simp [hz],link_row List.mem_cons_self List.mem_cons_self
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))⟩
        · exact ⟨z,by simp [hz],link_row List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))⟩
        · exact ⟨x,by simp [hx],.refl _⟩
        · exact ⟨x,by simp [hx],.refl _⟩
  | digon x c L R rest r _ ih =>
      refine labelConn_of_sim (fun u w huw => ?_) (fun u hu => ?_) (ih ne conn)
      · rcases huw with ⟨r',hr',hu,hw⟩ | rfl
        · rcases List.mem_cons.mp hr' with rfl | hr'
          · exact link_row List.mem_cons_self (List.mem_cons_of_mem _ hu) (List.mem_cons_of_mem _ hw)
          · rcases List.mem_cons.mp hr' with rfl | hr'
            · have sub : ∀ z ∈ R ++ [p c], z ∈ p c :: p x :: R := by
                intro z hz
                simp only [List.mem_append,List.mem_singleton] at hz
                rcases hz with hz | rfl
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)
                · exact List.mem_cons_self
              exact link_row (List.mem_cons_of_mem _ List.mem_cons_self) (sub _ hu) (sub _ hw)
            · exact link_row (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr')) hu hw
        · exact link_mate _ u
      · simp only [List.flatten_cons,List.mem_append,List.mem_cons] at hu
        rcases hu with (rfl | rfl | hu) | (rfl | rfl | hu) | hu
        · exact ⟨c,by simp,link_row List.mem_cons_self List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)⟩
        · exact ⟨u,by simp,.refl _⟩
        · exact ⟨u,by simp [hu],.refl _⟩
        · exact ⟨p c,by simp,.refl _⟩
        · exact ⟨p c,by simp,link_row (List.mem_cons_of_mem _ List.mem_cons_self)
            (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self⟩
        · exact ⟨u,by simp [hu],.refl _⟩
        · exact ⟨u,by simp [hu],.refl _⟩
  | perm rows rows' r hp _ ih =>
      refine labelConn_of_sim (fun x y hxy => ?_) (fun x hx => ⟨x,hp.flatten.mem_iff.mp hx,.refl _⟩) (ih ne conn)
      rcases hxy with ⟨r',hr',hx,hy⟩ | rfl
      · exact link_row (hp.mem_iff.mpr hr') hx hy
      · exact link_mate _ x
  | rotate row row' rest r hr _ ih =>
      refine labelConn_of_sim (fun x y hxy => ?_) (fun x hx => ⟨x,?_,.refl _⟩) (ih ne conn)
      · rcases hxy with ⟨r',hr',hx,hy⟩ | rfl
        · rcases List.mem_cons.mp hr' with rfl | hr'
          · exact link_row List.mem_cons_self (hr.mem_iff.mpr hx) (hr.mem_iff.mpr hy)
          · exact link_row (List.mem_cons_of_mem _ hr') hx hy
        · exact link_mate _ x
      · simp only [List.flatten_cons,List.mem_append] at hx ⊢
        exact hx.imp_left hr.mem_iff.mp

/-- **The rows of a connected map read through a labelling are connected.** -/
theorem labelConn_of_connected (M : MapCode) (hw : M.WellFormed) (conn : M.Connected) (e : Fin M.dartCount → α)
    (epair : ∀ d, e (M.pairing d) = p (e d)) {rows : List (List (Fin M.dartCount))} (hr : VertexRows M.rotation rows) :
    LabelConn p (rows.map (List.map e)) := by
  intro x hx y hy
  rw [← List.map_flatten] at hx hy
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
  clear ha hb hx hy
  have path := (M.mem_reachableFrom_iff_eqvGen hw a b).mp (conn a b)
  induction path with
  | rel a b h =>
      rcases h with h | h
      · obtain ⟨row,hrow,ha⟩ := List.mem_flatten.mp (hr.covers a)
        have hb : b ∈ row := by rw [← h,← hr.follows row hrow a ha]; exact List.formPerm_apply_mem_of_mem ha
        exact link_row (List.mem_map_of_mem hrow) (List.mem_map_of_mem ha) (List.mem_map_of_mem hb)
      · rw [← h,epair]
        exact link_mate _ _
  | refl a => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

/-- **A map whose labelled rows are connected is connected.** -/
theorem connected_of_labelConn (M : MapCode) (hw : M.WellFormed) (ℓ : Fin M.dartCount → α) (inj : Function.Injective ℓ)
    (pair : ∀ d, ℓ (M.pairing d) = p (ℓ d)) (invol : ∀ x, p (p x) = x) {rows : List (List (Fin M.dartCount))}
    (hr : VertexRows M.rotation rows) (conn : LabelConn p (rows.map (List.map ℓ))) : M.Connected := by
  classical
  intro s t
  rw [M.mem_reachableFrom_iff_eqvGen hw]
  set E := rows.map (List.map ℓ) with hE
  have img : ∀ x ∈ E.flatten, ∃ d, ℓ d = x := fun x hx => by
    rw [hE,← List.map_flatten] at hx
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨d,rfl⟩
  -- links keep the labels of darts
  have closed : ∀ x y, LabelLink p E x y → ((∃ d, ℓ d = x) ↔ ∃ d, ℓ d = y) := by
    intro x y hxy
    rcases hxy with ⟨r,hr',hx,hy⟩ | rfl
    · exact ⟨fun _ => img y (List.mem_flatten.mpr ⟨r,hr',hy⟩),fun _ => img x (List.mem_flatten.mpr ⟨r,hr',hx⟩)⟩
    · constructor
      · rintro ⟨d,rfl⟩
        exact ⟨M.pairing d,pair d⟩
      · rintro ⟨d,hd⟩
        exact ⟨M.pairing d,by rw [pair,hd,invol]⟩
  have closedE : ∀ x y, Relation.EqvGen (LabelLink p E) x y → ((∃ d, ℓ d = x) ↔ ∃ d, ℓ d = y) := by
    intro x y h
    induction h with
    | rel x y h => exact closed x y h
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  -- two darts of one row are joined by rotations
  have rowPath : ∀ row ∈ rows, ∀ a ∈ row, ∀ b ∈ row, Relation.EqvGen M.ComponentStep a b := by
    intro row hrow a ha b hb
    have hr' : VertexRows (M.rotationPermutation hw) rows := by
      have e : (⇑(M.rotationPermutation hw) : Fin M.dartCount → Fin M.dartCount) = M.rotation :=
        funext fun d => M.rotationPermutation_apply hw d
      rw [e]
      exact hr
    obtain ⟨n,hn⟩ := (sameCycle_of_mem_vertexRow hr' hrow ha hb).exists_nat_pow_eq
    have e : ((M.rotationPermutation hw) ^ n) a = M.rotation^[n] a := by
      rw [Equiv.Perm.coe_pow]
      congr 1
    rw [e] at hn
    rw [← hn]
    exact Relation.reflTransGen_le_eqvGen _ _ _ (M.rotation_iterate_reflTransGen a n)
  let pre : α → Fin M.dartCount := fun x => if h : ∃ d, ℓ d = x then Classical.choose h else s
  have preSpec : ∀ d, pre (ℓ d) = d := fun d => by
    have h : ∃ d', ℓ d' = ℓ d := ⟨d,rfl⟩
    simp only [pre,h,dite_true]
    exact inj (Classical.choose_spec h)
  have lift : ∀ x y, Relation.EqvGen (LabelLink p E) x y → (∃ d, ℓ d = x) →
      Relation.EqvGen M.ComponentStep (pre x) (pre y) := by
    intro x y h
    induction h with
    | rel x y h =>
        rintro ⟨d,rfl⟩
        obtain ⟨d',hd'⟩ := (closed _ _ h).mp ⟨d,rfl⟩
        subst hd'
        rw [preSpec,preSpec]
        rcases h with ⟨r,hr',hx,hy⟩ | h
        · obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hr'
          obtain ⟨a,ha,ea⟩ := List.mem_map.mp hx
          obtain ⟨b,hb,eb⟩ := List.mem_map.mp hy
          rw [← inj ea,← inj eb]
          exact rowPath row hrow a ha b hb
        · rw [← pair] at h
          rw [inj h]
          exact .rel _ _ (Or.inr rfl)
    | refl x => exact fun _ => .refl _
    | symm x y h ih => exact fun hx => .symm _ _ (ih ((closedE _ _ h).mpr hx))
    | trans x y z h1 _ ih1 ih2 => exact fun hx => .trans _ _ _ (ih1 hx) (ih2 ((closedE _ _ h1).mp hx))
  have hs : ℓ s ∈ E.flatten := by
    rw [hE,← List.map_flatten]; exact List.mem_map_of_mem (hr.covers s)
  have ht : ℓ t ∈ E.flatten := by
    rw [hE,← List.map_flatten]; exact List.mem_map_of_mem (hr.covers t)
  have := lift _ _ (conn _ hs _ ht) ⟨s,rfl⟩
  rwa [preSpec,preSpec] at this

end SymPlGH.Source.MapCode
