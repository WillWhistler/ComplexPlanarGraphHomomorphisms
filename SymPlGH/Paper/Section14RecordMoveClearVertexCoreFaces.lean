module

public import SymPlGH.Paper.Section14RecordMoveClearVertexCoreEntries
public import SymPlGH.Paper.Section14RecordFormsNodes

/-!
# The contents of the faces after the clearing of a vertex (proof of Theorem 14.10, `Clearing`)

The nodes written before do not change their values when the program and the expressions grow
(`nodeValue_extend_cv`). The faces after the clearing are the old faces with their new entries, each content the old one
with the cups of the face placed (`clearFaces_spec`). Blocks inserted into the parts of a list compose
(`Inserts.append_right`, `Inserts.prepend`, `Inserts.trans`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

theorem valuesFrom_getD_prefix (K : RecordKit) (ws : WordProgram) : ∀ (acc : List NVal) (es : List ENode) (i : ℕ),
    i < acc.length → (valuesFrom K ws acc es).getD i NVal.unit = acc.getD i NVal.unit
  | acc, [], i, _ => rfl
  | acc, e :: es, i, hi => by
    simp only [valuesFrom]
    rw [valuesFrom_getD_prefix K ws _ es i (by simp; omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- **A node keeps its value when the program and the expressions grow.** -/
theorem nodeValue_extend_cv (K : RecordKit) (hK : K.DetachedLocal) {r r' : Record} {more : WordProgram}
    (hp : r'.program = r.program ++ more) (he : r.exprs <+: r'.exprs) (hB : Backward r.program)
    (hbelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length) {i : ℕ} (hi : i < r.exprs.length) :
    nodeValue K r' i = nodeValue K r i := by
  obtain ⟨tl, htl⟩ := he
  unfold nodeValue
  rw [← htl, hp, valuesFrom_append', valuesFrom_getD_prefix K _ _ tl i (by rw [length_valuesFrom]; simp; omega),
    valuesFrom_append K hK r.program more hB [] r.exprs hbelow]

/-- The letters of a list of items are its legs. -/
theorem itemsLetters_eq (ws : WordProgram) (g : Naming) (l : List RItem) :
    itemsLetters ws l = (readingLegs ws g l).length := by
  induction l with
  | nil => rfl
  | cons it l ih =>
    simp only [itemsLetters, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp [readingLegs, RItem.legs, length_names]

/-! ## The faces after the clearing -/

/-- **The faces after the clearing**: each face keeps its darts, gets its new entries, and its content is the old one
with the cups of the face placed; the expressions grow. -/
theorem clearFaces_spec (K : RecordKit) (r : Record) (ws : WordProgram) (x : ℕ) (secs : List (List CTok)) :
    ∀ (fs : List (List ℕ × List (List RItem) × ℕ)) (E : List ENode) (Fs : List BVForm),
      (∀ f ∈ fs, f.2.2 < E.length) →
      (∃ more, (clearFaces r ws x secs fs (E, Fs)).2.1 = E ++ more) ∧
      List.Forall₂ (fun (f f' : List ℕ × List (List RItem) × ℕ) => f'.1 = f.1 ∧ f'.2.1 = clearEntries r x secs f ∧
        ∀ ρ : Record, (clearFaces r ws x secs fs (E, Fs)).2.1 <+: ρ.exprs →
          nodeValue K ρ f'.2.2 = insCups ρ.program (clearFaceCups r ws x secs f) (nodeValue K ρ f.2.2))
        fs (clearFaces r ws x secs fs (E, Fs)).1
  | [], E, Fs, _ => ⟨⟨[], by simp [clearFaces]⟩, .nil⟩
  | f :: fs, E, Fs, hfs => by
    have hf := hfs f List.mem_cons_self
    obtain ⟨⟨m₁, h₁, -⟩, -, h₃⟩ := placeCups_spec K (clearFaceCups r ws x secs f) (E, Fs, f.2.2) hf
    set t := placeCups (E, Fs, f.2.2) (clearFaceCups r ws x secs f) with ht
    have hfs' : ∀ f' ∈ fs, f'.2.2 < t.1.length := by
      intro f' hf'
      rw [h₁]; simp only [List.length_append]
      have := hfs f' (List.mem_cons_of_mem _ hf'); omega
    obtain ⟨⟨m₂, h₄⟩, h₅⟩ := clearFaces_spec K r ws x secs fs t.1 t.2.1 hfs'
    have e : clearFaces r ws x secs (f :: fs) (E, Fs) =
        ((f.1, clearEntries r x secs f, t.2.2) :: (clearFaces r ws x secs fs (t.1, t.2.1)).1,
          (clearFaces r ws x secs fs (t.1, t.2.1)).2) := rfl
    rw [e]
    refine ⟨⟨m₁ ++ m₂, by simp only; rw [h₄, h₁, List.append_assoc]⟩, .cons ⟨rfl, rfl, fun ρ hρ => ?_⟩ h₅⟩
    exact h₃ ρ (List.IsPrefix.trans ⟨m₂, h₄.symm⟩ hρ)

/-! ## Inserted blocks in parts of a list -/

theorem Inserts.append_right {ws : WordProgram} : ∀ {N₀ : List ℕ} {C : List ((ℕ × ℕ) × List ℕ)} {N : List ℕ},
    Inserts ws N₀ C N → ∀ Q : List ℕ, Inserts ws (N₀ ++ Q) C (N ++ Q)
  | _, _, _, .nil N, Q => .nil _
  | _, _, _, .cons N₀ p P B C N hB hp h, Q => by
    refine .cons _ p P B C _ hB (by simp; omega) ?_
    rw [List.take_append_of_le_length hp, List.drop_append_of_le_length hp]
    simpa [List.append_assoc] using Inserts.append_right h Q

/-- Positions shifted by `n`. -/
def shiftCups (n : ℕ) (C : List ((ℕ × ℕ) × List ℕ)) : List ((ℕ × ℕ) × List ℕ) :=
  C.map fun c => ((n + c.1.1, c.1.2), c.2)

theorem Inserts.prepend {ws : WordProgram} : ∀ {N₀ : List ℕ} {C : List ((ℕ × ℕ) × List ℕ)} {N : List ℕ},
    Inserts ws N₀ C N → ∀ P : List ℕ, Inserts ws (P ++ N₀) (shiftCups P.length C) (P ++ N)
  | _, _, _, .nil N, P => .nil _
  | _, _, _, .cons N₀ p P' B C N hB hp h, P => by
    refine .cons _ (P.length + p) P' B _ _ hB (by simp; omega) ?_
    rw [List.take_length_add_append, List.drop_length_add_append]
    have := Inserts.prepend h P
    simpa [List.append_assoc, shiftCups] using this

theorem Inserts.trans {ws : WordProgram} : ∀ {A : List ℕ} {C : List ((ℕ × ℕ) × List ℕ)} {B : List ℕ},
    Inserts ws A C B → ∀ {C' : List ((ℕ × ℕ) × List ℕ)} {D : List ℕ}, Inserts ws B C' D → Inserts ws A (C ++ C') D
  | _, _, _, .nil _, _, _, h' => h'
  | _, _, _, .cons N₀ p P B C N hB hp h, _, _, h' => .cons _ p P B _ _ hB hp (Inserts.trans h h')

/-- **The blocks of a run of slots**: when each slot has its old legs with its blocks inserted at its cups, the run
has its old legs with the blocks of all slots inserted at the cups of the run. -/
theorem inserts_run (r : Record) (ws : WordProgram) (g : Naming) (x : ℕ) (secs : List (List CTok))
    (oldOf : ((ℕ × ℕ) × List RItem) → List ℕ) (cupsOf : ((ℕ × ℕ) × List RItem) → List ((ℕ × ℕ) × List ℕ)) :
    ∀ qs : List ((ℕ × ℕ) × List RItem),
      (∀ q ∈ qs, (cupsOf q).map Prod.fst = clearEntryCups r ws x secs q.1.1 q.1.2 q.2 ∧
        Inserts ws (oldOf q) (cupsOf q) (readingLegs ws g (clearEntry r x secs q.1.1 q.1.2 q.2))) →
      ∃ C : List ((ℕ × ℕ) × List ℕ), C.map Prod.fst = runCups r ws x secs qs ∧
        C.map Prod.snd = qs.flatMap (fun q => (cupsOf q).map Prod.snd) ∧
        C.map (fun c => (c.1.2, c.2)) = qs.flatMap (fun q => (cupsOf q).map fun c => (c.1.2, c.2)) ∧
        Inserts ws (qs.flatMap oldOf) C (qs.flatMap fun q => readingLegs ws g (clearEntry r x secs q.1.1 q.1.2 q.2))
  | [], _ => ⟨[], rfl, rfl, rfl, .nil _⟩
  | q :: qs, h => by
    obtain ⟨h₁, h₂⟩ := h q List.mem_cons_self
    obtain ⟨C, hC₁, hC₂, hC₄, hC₃⟩ := inserts_run r ws g x secs oldOf cupsOf qs fun q' hq' => h q' (List.mem_cons_of_mem _ hq')
    refine ⟨cupsOf q ++ shiftCups (readingLegs ws g (clearEntry r x secs q.1.1 q.1.2 q.2)).length C, ?_, ?_, ?_, ?_⟩
    · simp only [List.map_append, h₁, runCups, shiftCups, List.map_map, ← hC₁, itemsLetters_eq ws g]
      rfl
    · simp only [List.map_append, List.flatMap_cons, shiftCups, List.map_map]
      rw [← hC₂]
      rfl
    · simp only [List.map_append, List.flatMap_cons, shiftCups, List.map_map]
      rw [← hC₄]
      rfl
    · simp only [List.flatMap_cons]
      exact Inserts.trans (h₂.append_right _) (hC₃.prepend _)

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

theorem dartsOf_map_val {m : ℕ} (e : Dt ≃ Fin m) : ∀ (l : List ℕ), (∀ i ∈ l, i < m) →
    (dartsOf e l).map (fun w => (e w).val) = l
  | [], _ => rfl
  | i :: l, h => by
    have hi := h i List.mem_cons_self
    have ih := dartsOf_map_val e l fun j hj => h j (List.mem_cons_of_mem _ hj)
    simp only [dartsOf, List.filterMap_cons, hi, ↓reduceDIte, List.map_cons] at ih ⊢
    rw [ih]
    simp

theorem forall₂_zip_map {α β γ : Type} {R : α → β → Prop} {R' : α → γ → Prop} {G : α × β → γ} :
    ∀ {A : List α} {B : List β}, List.Forall₂ R A B → (∀ a b, R a b → (a, b) ∈ A.zip B → R' a (G (a, b))) →
      List.Forall₂ R' A ((A.zip B).map G)
  | [], [], .nil, _ => .nil
  | _ :: _, _ :: _, .cons h₁ h₂, h => .cons (h _ _ h₁ List.mem_cons_self)
      (forall₂_zip_map h₂ fun a b hab ha => h a b hab (List.mem_cons_of_mem _ ha))

/-- **The new entries of a face**, slot by slot, from the old ones. -/
theorem face_entries_new {r : Record} (e : Dt ≃ Fin r.graph.count) (x : ℕ) (secs : List (List CTok))
    (f : List ℕ × List (List RItem) × ℕ) (hlt : ∀ i ∈ f.1, i < r.graph.count)
    {Rold : Dt × Dt → List RItem → Prop} {Rnew : Dt × Dt → List RItem → Prop}
    (hold : List.Forall₂ Rold ((dartsOf e f.1).zip ((dartsOf e f.1).rotate ((dartsOf e f.1).length - 1))) f.2.1)
    (hslot : ∀ w w' en, Rold (w, w') en →
      ((w, w'), en) ∈ ((dartsOf e f.1).zip ((dartsOf e f.1).rotate ((dartsOf e f.1).length - 1))).zip f.2.1 →
      Rnew (w, w') (clearEntry r x secs (e w).val (e w').val en)) :
    List.Forall₂ Rnew ((dartsOf e f.1).zip ((dartsOf e f.1).rotate ((dartsOf e f.1).length - 1)))
      (clearEntries r x secs f) := by
  set D := dartsOf e f.1 with hD
  have hDm := dartsOf_map_val e f.1 hlt
  have hlen : D.length = f.1.length := by rw [← hDm, List.length_map]
  have hzip : (D.zip (D.rotate (D.length - 1))).map
      (Prod.map (fun w : Dt => (e w).val) (fun w : Dt => (e w).val)) = f.1.zip (f.1.rotate (f.1.length - 1)) := by
    rw [← List.zip_map, List.map_rotate, hDm, hlen]
  have hnew : clearEntries r x secs f = ((D.zip (D.rotate (D.length - 1))).zip f.2.1).map
      (fun q => clearEntry r x secs (e q.1.1).val (e q.1.2).val q.2) := by
    unfold clearEntries faceSlots
    rw [← hzip, List.zip_map_left, List.map_map]
    rfl
  rw [hnew]
  exact forall₂_zip_map hold fun a b hab ha => hslot a.1 a.2 b hab ha

theorem valid_map_iff_core (dim : ℕ → ℕ) (ltr : ℕ → Letter) (ℓ : ℕ → ℕ) :
    ∀ N : List ℕ, Valid dim (N.map ltr) (N.map ℓ) ↔ ∀ n ∈ N, ℓ n < dim (ltr n).1
  | [] => by simp [Valid]
  | n :: N => by
    have := valid_map_iff_core dim ltr ℓ N
    simp only [Valid, List.map_cons, List.forall₂_cons, List.mem_cons, forall_eq_or_imp] at this ⊢
    rw [this]

theorem Inserts.subset {ws : WordProgram} : ∀ {N₀ : List ℕ} {C : List ((ℕ × ℕ) × List ℕ)} {N : List ℕ},
    Inserts ws N₀ C N → ∀ n ∈ N₀, n ∈ N
  | _, _, _, .nil _, n, hn => hn
  | _, _, _, .cons N₀ p P B C N _ _ h, n, hn => by
    refine Inserts.subset h n ?_
    rw [← List.take_append_drop p N₀] at hn
    rcases List.mem_append.mp hn with hn | hn
    · exact List.mem_append_left _ (List.mem_append_left _ hn)
    · exact List.mem_append_right _ hn

/-- **The content of a face after the clearing agrees with the cleared state**, at every valid index list: the old
content read on the old legs with their new names, the cups at the inserted blocks, and the old map of the state with
the cups of the state. -/
theorem face_content {dim : ℕ → ℕ} {ltr : ℕ → Letter} {ws : WordProgram} {σ : ℕ → ℕ} {L N : List ℕ}
    {C : List ((ℕ × ℕ) × List ℕ)} (hins : Inserts ws (L.map σ) C N) (hnd : N.Nodup)
    (hσ : ∀ n, ltr (σ n) = ltr n) {v : NVal} {M M₃ : List ℕ → ℂ} {t t₃ : ℕ}
    (hold : ∀ l, Valid dim (L.map ltr) l → M (l.rotate t) = v.f l [])
    {Q : List (Word × List ℕ × List ℕ)}
    (hstate : ∀ ℓ : ℕ → ℕ, (∀ n ∈ N, ℓ n < dim (ltr n).1) → M₃ ((N.rotate t₃).map ℓ) =
      M ((L.rotate t).map (ℓ ∘ σ)) * (Q.map fun y => joinVal y.2.1 y.2.2 ℓ).prod)
    (hprod : ∀ ℓ : ℕ → ℕ, (C.map fun c => cupLen (ws.word c.1.2).length (c.2.map ℓ)).prod =
      (Q.map fun y => joinVal y.2.1 y.2.2 ℓ).prod) :
    ∀ l, Valid dim (N.map ltr) l → M₃ (l.rotate t₃) = (insCups ws (C.map Prod.fst) v).f l [] := by
  intro l hl
  have hlen : l.length = N.length := by have := hl.length_eq; simp at this; omega
  set ℓ := assign (fun _ => 0) N l with hℓ
  have hlN : N.map ℓ = l := map_assign _ N l hnd hlen
  have hv₃ : ∀ n ∈ N, ℓ n < dim (ltr n).1 := by
    have h' := hl
    rw [← hlN, valid_map_iff_core] at h'
    exact h'
  rw [← hlN, ← List.map_rotate, hstate ℓ hv₃, insCups_value ws ℓ hins v, hprod ℓ]
  have hv : Valid dim (L.map ltr) (L.map (ℓ ∘ σ)) := by
    rw [valid_map_iff_core]
    rw [← hlN, valid_map_iff_core] at hl
    intro n hn
    have := hl (σ n) (hins.subset _ (List.mem_map_of_mem hn))
    rw [hσ] at this
    exact this
  have e₁ : M ((L.rotate t).map (ℓ ∘ σ)) = v.f ((L.map σ).map ℓ) [] := by
    rw [List.map_rotate, hold _ hv, List.map_map]
  rw [e₁]
  ring

end SymPlGH.Paper.Section14Record
