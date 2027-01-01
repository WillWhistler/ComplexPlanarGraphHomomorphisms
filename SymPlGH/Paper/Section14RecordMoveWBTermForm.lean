module

public import SymPlGH.Paper.Section14RecordMoveWBPieces

/-!
# The unshaded bigon on records: the one-term normal form of the disk (Theorem 14.10)

The content of the cleared disk of an unshaded bigon is a face of the record, and its stored base-vector form
`J(β_{N'} ⊗ β_N)` (Lemma 14.20(a)) is a one-term normal form of the map of the disk: the base vectors of bank wires
are the vacua of their letters, so the state of the term `J(ω_B ⊗ ω_A)` with `B` the letter of the right wire and `A`
that of the left wire is the content.

* `formTerm`: the term of a base-vector form; `wbTermOf`: the term of the form of the content of the face of a dart.
* `baseOf_tgt_f`: the base vectors of a form are the vacua of its letters.
* `formTerm_state`, `formTerm_expansion`: the term of a sound form expands its node.
* `wbTermOf_expansion`: the term of the face of a dart expands its content.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

/-! ## The terms -/

/-- **The term of a base-vector form**: the letter of the right wire, the letter of the left wire, and the map of the
form. -/
def formTerm (K : RecordKit) (r : Record) (wire : ℕ → Letter) (fm : BVForm) : NFTerm :=
  ⟨fm.right.map wire, fm.left.map wire, (nodeValue K r fm.map).f⟩

/-- The face of a record holding the dart `i`. -/
def Record.faceOf (r : Record) (i : ℕ) : Option (List ℕ × List (List RItem) × ℕ) :=
  r.faces.find? fun f => decide (i ∈ f.1)

/-- A stored form of the node `n`. -/
def Record.formOfNode (r : Record) (n : ℕ) : Option BVForm :=
  r.forms.find? fun fm => decide (fm.node = n)

/-- **The term of the face of the dart `i`**: the term of the stored form of its content. -/
def wbTermOf (K : RecordKit) (wire : ℕ → Letter) (r : Record) (i : ℕ) : NFTerm :=
  match r.faceOf i with
  | none => ⟨none, none, fun _ _ => 0⟩
  | some f =>
    match r.formOfNode f.2.2 with
    | none => ⟨none, none, fun _ _ => 0⟩
    | some fm => formTerm K r wire fm

/-! ## The base vectors are the vacua -/

/-- The product of the vacua of a concatenation splits at a valid index list. -/
theorem vacProd_append_valid {dim : ℕ → ℕ} (vac : Letter → ℕ → ℂ) : ∀ (U W : Word) (m : List ℕ),
    Valid dim (U ++ W) m → vacProd vac (U ++ W) m = vacProd vac U (m.take U.length) * vacProd vac W (m.drop U.length)
  | [], W, m, _ => by simp [vacProd]
  | x :: U, W, m, hm => by
      obtain ⟨a, m', rfl, -, hm'⟩ := valid_cons_split hm
      simp only [List.cons_append, vacProd, List.length_cons, List.take_succ_cons, List.drop_succ_cons]
      rw [vacProd_append_valid vac U W m' hm', mul_assoc]

/-- The base vector of a bank wire is the vacuum of its letter, on that letter. -/
def BaseIsVac (K : RecordKit) (wire : ℕ → Letter) (vac : Letter → ℕ → ℂ) (N : ℕ) : Prop :=
  (K.base N).src = [] ∧ (K.base N).tgt = [wire N] ∧ ∀ a, (K.base N).f [a] [] = vac (wire N) a

/-- The base vector of an optional bank wire (the unit when absent). -/
theorem optBase_spec {K : RecordKit} {wire : ℕ → Letter} {vac : Letter → ℕ → ℂ} (O : Option ℕ)
    (h : ∀ N, O = some N → BaseIsVac K wire vac N) :
    ((O.map K.base).getD NVal.unit).tgt = (O.map wire).toList ∧
      ∀ (dim : ℕ → ℕ) (m : List ℕ), Valid dim (O.map wire).toList m →
        ((O.map K.base).getD NVal.unit).f m [] = vacProd vac (O.map wire).toList m := by
  cases O with
  | none =>
      refine ⟨rfl, fun dim m hm => ?_⟩
      cases hm
      simp [NVal.unit, vacProd]
  | some N =>
      obtain ⟨-, ht, hf⟩ := h N rfl
      refine ⟨by simpa using ht, fun dim m hm => ?_⟩
      simp only [Option.map_some, Option.getD_some, Option.toList_some] at hm ⊢
      obtain ⟨a, rfl, -⟩ := valid_single hm
      rw [hf a]
      simp [vacProd]

/-- **The base vectors of a form are the vacua of its letters** (Lemma 14.13, (B2)): on the word `B A` of the letters
of the right and the left wire. -/
theorem baseOf_tgt_f {K : RecordKit} {wire : ℕ → Letter} {vac : Letter → ℕ → ℂ} (R L : Option ℕ)
    (hR : ∀ N, R = some N → BaseIsVac K wire vac N) (hL : ∀ N, L = some N → BaseIsVac K wire vac N) :
    (K.baseOf R L).tgt = (R.map wire).toList ++ (L.map wire).toList ∧
      ∀ (dim : ℕ → ℕ) (m : List ℕ), Valid dim ((R.map wire).toList ++ (L.map wire).toList) m →
        (K.baseOf R L).f m [] = vacProd vac ((R.map wire).toList ++ (L.map wire).toList) m := by
  obtain ⟨tR, fR⟩ := optBase_spec (K := K) (vac := vac) R hR
  obtain ⟨tL, fL⟩ := optBase_spec (K := K) (vac := vac) L hL
  refine ⟨by simp only [RecordKit.baseOf, NVal.tensor, tR, tL], fun dim m hm => ?_⟩
  rw [vacProd_append_valid vac _ _ m hm]
  simp only [RecordKit.baseOf, NVal.tensor, List.take_nil, List.drop_nil, tR]
  rw [fR dim _ (Valid.take_append hm), fL dim _ (Valid.drop_append hm)]

/-! ## The term of a sound form -/

section Form

variable {K : RecordKit} {Kt : OpenKit} {wire : ℕ → Letter} {vac : Letter → ℕ → ℂ} {r : Record} {fm : BVForm}

/-- **The form `fm` is sound in `r`** (the clause of `Record.FormsSound` for one form). -/
def FormClause (K : RecordKit) (Kt : OpenKit) (r : Record) (fm : BVForm) : Prop :=
  fm.node < r.exprs.length ∧ fm.map < r.exprs.length ∧
    (nodeValue K r fm.map).src = (K.baseOf fm.right fm.left).tgt ∧
    (∀ o, Valid K.A.dim (nodeValue K r fm.node).tgt o →
      (nodeValue K r fm.node).f o [] = (NVal.comp K.A.dim (K.baseOf fm.right fm.left) (nodeValue K r fm.map)).f o []) ∧
    ∀ s : Bool, IsNaturalMap Kt.dim Kt.q (Kt.pass s) (nodeValue K r fm.map).src (nodeValue K r fm.map).tgt
      (nodeValue K r fm.map).f

/-- **The term of a sound form has the state of its node** at every valid index list of the node's string, when the
base vectors of its wires are the vacua of their letters and the map is on the string of the base vectors. -/
theorem formTerm_state (hdim : K.A.dim = Kt.dim) (hs : FormClause K Kt r fm)
    (hR : ∀ N, fm.right = some N → BaseIsVac K wire vac N) (hL : ∀ N, fm.left = some N → BaseIsVac K wire vac N)
    (o : List ℕ) (ho : Valid Kt.dim (nodeValue K r fm.node).tgt o) :
    (nodeValue K r fm.node).f o [] = (formTerm K r wire fm).state Kt.dim vac o := by
  obtain ⟨-, -, hsrc, hv, -⟩ := hs
  obtain ⟨tB, fB⟩ := baseOf_tgt_f (K := K) (vac := vac) fm.right fm.left hR hL
  rw [hv o (by rw [hdim]; exact ho)]
  simp only [NVal.comp, ← hsrc, ite_true, NFTerm.state, NFTerm.word, formTerm, hdim]
  rw [hsrc, tB]
  exact sumOver_congr Kt.dim _ fun m hm => by rw [fB Kt.dim m hm]

/-- **The term of a sound form is a one-term normal form of its node** (Lemma 14.20(a)): the map `R` on
the word `Y`, equal on the valid index lists to the node on its string `Y`, is the state of the term; its letters are
in the banks, and its map is generated and natural for the passages of both strands. -/
theorem formTerm_expansion (hdim : K.A.dim = Kt.dim) (hs : FormClause K Kt r fm)
    {bank : Bool → Letter → Prop} {GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop}
    (hbase : ∀ N, (bank true (wire N) ∨ bank false (wire N)) → BaseIsVac K wire vac N)
    (hbR : ∀ N, fm.right = some N → bank true (wire N)) (hbL : ∀ N, fm.left = some N → bank false (wire N))
    (hgen : GenMap (nodeValue K r fm.map).src (nodeValue K r fm.map).tgt (nodeValue K r fm.map).f)
    {Y : Word} (hY : (nodeValue K r fm.node).tgt = Y) (hYm : (nodeValue K r fm.map).tgt = Y)
    {R : List ℕ → ℂ} (hRY : ∀ y, Valid Kt.dim Y y → R y = (nodeValue K r fm.node).f y []) :
    NFExpansion Kt.dim Kt.q Kt.pass bank vac GenMap Y R [formTerm K r wire fm] := by
  have hR : ∀ N, fm.right = some N → BaseIsVac K wire vac N := fun N hN => hbase N (Or.inl (hbR N hN))
  have hL : ∀ N, fm.left = some N → BaseIsVac K wire vac N := fun N hN => hbase N (Or.inr (hbL N hN))
  have hword : (formTerm K r wire fm).word = (nodeValue K r fm.map).src := by
    rw [hs.2.2.1, (baseOf_tgt_f (K := K) (vac := vac) fm.right fm.left hR hL).1]
    rfl
  refine ⟨fun y hy => ?_, fun τ hτ => ?_⟩
  · rw [hRY y hy, formTerm_state hdim hs hR hL y (by rw [hY]; exact hy)]
    simp
  · rw [List.mem_singleton] at hτ
    subst hτ
    refine ⟨fun M hM => ?_, fun M hM => ?_, ?_, fun sh => ?_⟩
    · obtain ⟨N, hN, rfl⟩ := Option.mem_map.mp hM
      exact hbR N hN
    · obtain ⟨N, hN, rfl⟩ := Option.mem_map.mp hM
      exact hbL N hN
    · rw [hword, ← hYm]
      exact hgen
    · rw [hword, ← hYm]
      exact hs.2.2.2.2 sh

end Form

/-! ## The term of the face of a dart -/

/-- Two members of a list whose dart lists are disjoint and share a dart are equal. -/
theorem eq_of_mem_flatMap_nodup {α : Type} : ∀ (l : List (List ℕ × α)), (l.flatMap Prod.fst).Nodup →
    ∀ {f g : List ℕ × α}, f ∈ l → g ∈ l → ∀ {i : ℕ}, i ∈ f.1 → i ∈ g.1 → f = g
  | [], _, _, _, hf, _, _, _, _ => by simp at hf
  | a :: l, nd, f, g, hf, hg, i, hif, hig => by
      rw [List.flatMap_cons, List.nodup_append] at nd
      rcases List.mem_cons.mp hf with rfl | hf' <;> rcases List.mem_cons.mp hg with rfl | hg'
      · rfl
      · exact absurd rfl (nd.2.2 i hif i (List.mem_flatMap.mpr ⟨g, hg', hig⟩))
      · exact absurd rfl (nd.2.2 i hig i (List.mem_flatMap.mpr ⟨f, hf', hif⟩))
      · exact eq_of_mem_flatMap_nodup l nd.2.1 hf' hg' hif hig

/-- **The face of a dart** in a record whose faces hold each dart at most once. -/
theorem Record.faceOf_eq {r : Record} (hnd : (r.faces.flatMap Prod.fst).Nodup)
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {i : ℕ} (hi : i ∈ f.1) : r.faceOf i = some f := by
  unfold Record.faceOf
  cases hc : r.faces.find? (fun f => decide (i ∈ f.1)) with
  | none =>
      rw [List.find?_eq_none] at hc
      exact absurd (by simpa using hi) (hc f hf)
  | some g =>
      have hig : i ∈ g.1 := by simpa using List.find?_some hc
      rw [eq_of_mem_flatMap_nodup r.faces hnd (List.mem_of_find?_eq_some hc) hf hig hi]

/-- A content with a stored form has a stored form found by `formOfNode`. -/
theorem Record.formOfNode_spec {r : Record} {n : ℕ} (h : ∃ fm ∈ r.forms, fm.node = n) :
    ∃ fm, r.formOfNode n = some fm ∧ fm ∈ r.forms ∧ fm.node = n := by
  unfold Record.formOfNode
  cases hc : r.forms.find? (fun fm => decide (fm.node = n)) with
  | none =>
      rw [List.find?_eq_none] at hc
      obtain ⟨fm, hfm, e⟩ := h
      exact absurd (by simpa using e) (hc fm hfm)
  | some fm => exact ⟨fm, rfl, List.mem_of_find?_eq_some hc, by simpa using List.find?_some hc⟩

/-- **The term of the face of a dart is a one-term normal form of its content** (proof of Theorem 14.10, `The
content`): when the base vectors of bank wires are their vacua and the forms are sound, on bank wires, with generated
maps, a map `R` on `Y` that is the content of the face of `i`, on its string
`Y`, is the state of `wbTermOf K wire r i`. -/
theorem wbTermOf_expansion {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {wire : ℕ → Letter}
    {vac : Letter → ℕ → ℂ} {bank : Bool → Letter → Prop} {GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop}
    {r : Record} (hdim : K.A.dim = Kt.dim) (inv : StageInv K letters r) (sound : r.FormsSound K Kt)
    (hbase : ∀ N, (bank true (wire N) ∨ bank false (wire N)) → BaseIsVac K wire vac N)
    (hbanks : ∀ fm ∈ r.forms, (∀ N, fm.right = some N → bank true (wire N)) ∧
      (∀ N, fm.left = some N → bank false (wire N)))
    (hgen : ∀ fm ∈ r.forms, GenMap (nodeValue K r fm.map).src (nodeValue K r fm.map).tgt (nodeValue K r fm.map).f)
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {i : ℕ} (hi : i ∈ f.1)
    {Y : Word} (hY : (nodeValue K r f.2.2).tgt = Y)
    {R : List ℕ → ℂ} (hRY : ∀ y, Valid Kt.dim Y y → R y = contentMap K r f.2.2 y) :
    NFExpansion Kt.dim Kt.q Kt.pass bank vac GenMap Y R [wbTermOf K wire r i] := by
  obtain ⟨fm, hfo, hfm, hnode⟩ := Record.formOfNode_spec (sound.2 f hf)
  have hterm : wbTermOf K wire r i = formTerm K r wire fm := by
    unfold wbTermOf
    rw [Record.faceOf_eq inv.facesNodup.1 hf hi]
    simp only
    rw [hfo]
  rw [hterm]
  have hs : FormClause K Kt r fm := sound.1 fm hfm
  have hn := hs.1
  have hm := hs.2.1
  -- the map of the form is on the string of its node
  have hYm : (nodeValue K r fm.map).tgt = Y := by
    obtain ⟨src, tgt, e₁, e₂⟩ := inv.formItems fm hfm
    obtain ⟨s₁, t₁, l₁, -, w₁, -⟩ := inv.typed fm.node hn
    obtain ⟨s₂, t₂, l₂, -, w₂, -⟩ := inv.typed fm.map hm
    rw [e₁, Option.some.injEq, Prod.mk.injEq] at l₁
    rw [e₂, Option.some.injEq, Prod.mk.injEq] at l₂
    rw [← w₂, ← l₂.2, l₁.2, w₁, hnode, hY]
  exact formTerm_expansion hdim hs hbase (hbanks fm hfm).1 (hbanks fm hfm).2 (hgen fm hfm)
    (by rw [hnode]; exact hY) hYm fun y hy => by rw [hRY y hy, hnode]; rfl

/-! ## The disk of the state -/

/-- A member of the first list of a `Forall₂` has a partner in the second. -/
theorem forall₂_exists_of_mem {α β : Type} {P : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ P l₁ l₂ → ∀ {a : α}, a ∈ l₁ → ∃ b ∈ l₂, P a b
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons hab rest, a, h => by
      rcases List.mem_cons.mp h with rfl | h'
      · exact ⟨_, List.mem_cons_self, hab⟩
      · obtain ⟨b, hb, p⟩ := forall₂_exists_of_mem rest h'
        exact ⟨b, List.mem_cons_of_mem _ hb, p⟩

/-- The dart of an enumerated number is a dart of a list holding the number. -/
theorem mem_dartsOf_of_val {Dt : Type} {m : ℕ} (e : Dt ≃ Fin m) {ds : List ℕ} {d : Dt} (h : (e d).val ∈ ds) :
    d ∈ dartsOf e ds := by
  unfold dartsOf
  rw [List.mem_filterMap]
  exact ⟨(e d).val, h, by simp⟩

/-- A list of distinct entries fixed by a rotation: every list of its length is fixed by that rotation. -/
theorem rotate_eq_of_nodup {α β : Type} {l : List α} (hl : l.Nodup) {t : ℕ} (h : l.rotate t = l) {y : List β}
    (hy : y.length = l.length) : y.rotate t = y := by
  rcases hl.rotate_eq_self_iff.mp h with h' | h'
  · rw [← List.rotate_mod, hy, h', List.rotate_zero]
  · subst h'
    rw [List.length_nil, List.length_eq_zero_iff] at hy
    subst hy
    rfl

/-- **The term of the disk is a one-term normal form of its map** (proof of Theorem 14.10, `The content`): let the
record `r` describe the state `s` with the enumeration `e`, its disk unrotated on the word `Y` of the sides
`stackFirst psX ++ stackFirst psY` (distinct), and let `⟨[φ, d], R⟩` be the only white face of `s` holding
`d`, outside the outer face, reading those sides. Then `wbTermOf K wire r (e d)` is a one-term normal form of `R`. -/
theorem wbTermOf_disk {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {wire : ℕ → Letter}
    {vac : Letter → ℕ → ℂ} {bank : Bool → Letter → Prop} {GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop}
    {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count}
    {s : OState Dt} (hden : DenotesE Kt K r nm e s) (inv : StageInv K letters r) (sound : r.FormsSound K Kt)
    (hbase : ∀ N, (bank true (wire N) ∨ bank false (wire N)) →
      (K.base N).src = [] ∧ (K.base N).tgt = [wire N] ∧ ∀ a, (K.base N).f [a] [] = vac (wire N) a)
    (hbanks : ∀ fm ∈ r.forms, (∀ N, fm.right = some N → bank true (wire N)) ∧
      (∀ N, fm.left = some N → bank false (wire N)))
    (hgen : ∀ fm ∈ r.forms, GenMap (nodeValue K r fm.map).src (nodeValue K r fm.map).tgt (nodeValue K r fm.map).f)
    {psX psY : StripStack} {Y : Word} {d φ : Dt} (hdisk : DiskUnrotated K r nm (e d).val psX psY Y)
    {R : List ℕ → ℂ} (huniq : ∀ w ∈ s.whites, d ∈ w.ds → w = ⟨[φ, d], R⟩)
    (hnout : ∀ ds₀, s.pieces = [.face ds₀] → d ∉ ds₀)
    (hread : s.deco.reading [φ, d] = (stackFirst psX ++ stackFirst psY).map Sum.inl)
    (hnd : (stackFirst psX ++ stackFirst psY).Nodup) (hY : Y = (stackFirst psX ++ stackFirst psY).map s.ltr) :
    NFExpansion Kt.dim Kt.q Kt.pass bank vac GenMap Y R [wbTermOf K wire r (e d).val] := by
  obtain ⟨f, hf, hif, -, hrl, -, htgt⟩ := hdisk
  obtain ⟨outer, inner, hfaces, ⟨ds₀, hp, hfm₀⟩, ws, hperm, hall⟩ := hden.2.1.2.2.2.2.2.2.2
  have hdf : d ∈ dartsOf e f.1 := mem_dartsOf_of_val e hif
  rw [hfaces] at hf
  rcases List.mem_cons.mp hf with rfl | hfi
  · obtain ⟨j, -, hds₀, -⟩ := hfm₀.2
    exact absurd (by rw [hds₀]; exact (List.mem_rotate).mpr hdf) (hnout ds₀ hp)
  · obtain ⟨w, hwm, hfw⟩ := forall₂_exists_of_mem hall hfi
    obtain ⟨j, t, hwds, hwr, hval⟩ := hfw.2
    have hws : w ∈ s.whites := hperm.subset hwm
    have hdw : d ∈ w.ds := by rw [hwds]; exact (List.mem_rotate).mpr hdf
    obtain rfl := huniq w hws hdw
    change s.deco.reading [φ, d] = _ at hwr
    rw [hread, hrl] at hwr
    have hnd' : ((stackFirst psX ++ stackFirst psY).map (Sum.inl : ℕ → ℕ ⊕ ℕ)).Nodup :=
      hnd.map Sum.inl_injective
    refine wbTermOf_expansion (letters := letters) hden.1 inv sound hbase hbanks hgen
      (by rw [hfaces]; exact List.mem_cons_of_mem _ hfi) hif htgt fun y hy => ?_
    have hlen : y.length = ((stackFirst psX ++ stackFirst psY).map (Sum.inl : ℕ → ℕ ⊕ ℕ)).length := by
      rw [hY] at hy
      have := List.Forall₂.length_eq hy
      simp only [List.length_map] at this ⊢
      omega
    have hrot := rotate_eq_of_nodup hnd' hwr.symm hlen
    have := hval y (by rw [hrl, ← hY, hden.1]; exact hy)
    rw [hrot] at this
    exact this

end SymPlGH.Paper.Section14Record
