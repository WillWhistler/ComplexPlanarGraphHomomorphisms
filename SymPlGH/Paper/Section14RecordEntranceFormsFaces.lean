module

public import SymPlGH.Paper.Section14RecordEntranceFormsValues

/-!
# The faces of the record of `D₀` with forms (Lemma 14.21)

The record `entranceWithForms` has the faces of the record of `D₀` with the same walks and readings, its program
extends that of `D₀` by the leaves of the bank wires, and the content of every face has the value of the content of
the face of `D₀`. So its faces are the faces of the open state of `D₀` (`entranceWithForms_faces`), and its
expressions have at most `33|G|` nodes (`entranceWithForms_exprNodes_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open

/-! ## Trees on the first nodes of a program -/

/-- **The nodes of the program of a tree lie below `b`**: its leaves are fixed tensors on no source and cups, and the
nodes they and its closings read are below `b`. -/
def ETree.Below (b : ℕ) : ETree → Prop
  | .node (.fixed _ s g) => s = [] ∧ ∀ p ∈ g, p < b
  | .node (.cup p) => p < b
  | .node _ => False
  | .rot t _ => t.Below b
  | .juxt a b' => a.Below b ∧ b'.Below b
  | .close t _ p => p < b ∧ t.Below b
  | .scalar _ t => t.Below b

theorem legWord_append_of_lt (ws more : WordProgram) (g : List ℕ) (h : ∀ p ∈ g, p < ws.length) :
    legWord (ws ++ more) g = legWord ws g := by
  unfold legWord
  exact List.flatMap_congr fun p hp => WordProgram.word_append ws more (h p hp)

/-- **A tree on the first nodes of a program has the same value on a longer program.** -/
theorem efVal_append (K : RecordKit) (ws more : WordProgram) :
    ∀ t : ETree, t.Below ws.length → t.efVal K (ws ++ more) = t.efVal K ws
  | .node (.fixed c s g), ⟨hs, hg⟩ => by
    subst hs
    simp only [ETree.efVal, ENode.value, legWord_append_of_lt ws more g hg]
    rfl
  | .node (.cup p), h => by
    simp only [ETree.efVal, ENode.value, WordProgram.word_append ws more h]
  | .rot t k, h => by simp only [ETree.efVal, efVal_append K ws more t h]
  | .juxt a b, h => by simp only [ETree.efVal, efVal_append K ws more a h.1, efVal_append K ws more b h.2]
  | .close t i p, h => by simp only [ETree.efVal, efVal_append K ws more t h.2, WordProgram.word_append ws more h.1]
  | .scalar c t, h => by simp only [ETree.efVal, efVal_append K ws more t h]

theorem below_foldl_juxt (b : ℕ) : ∀ (ts : List ETree) (t : ETree), t.Below b → (∀ u ∈ ts, u.Below b) →
    (ts.foldl ETree.juxt t).Below b
  | [], _, ht, _ => ht
  | u :: ts, t, ht, hu => below_foldl_juxt b ts _ ⟨ht, hu u (by simp)⟩ fun u' hu' => hu u' (by simp [hu'])

theorem below_withScalars (b : ℕ) : ∀ (cs : List ℕ) (t : ETree), t.Below b → (withScalars t cs).Below b
  | [], _, ht => ht
  | c :: cs, t, ht => by
    unfold withScalars
    rw [List.foldl_cons]
    exact below_withScalars b cs (ETree.scalar c t) ht

/-! ## Faces that agree -/

theorem forall₂_triple {α β γ δ : Type} {R₁ : α → β → Prop} {R₂ : γ → β → Prop} {R₃ : γ → δ → Prop}
    {Rf : α → δ → Prop} (H : ∀ a b c e, R₁ a b → R₂ c b → R₃ c e → Rf a e) :
    ∀ {A : List α} {Bs : List β} {Cs : List γ} {Es : List δ},
      List.Forall₂ R₁ A Bs → List.Forall₂ R₂ Cs Bs → List.Forall₂ R₃ Cs Es → List.Forall₂ Rf A Es
  | [], [], [], [], .nil, .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, _ :: _, .cons h₁ t₁, .cons h₂ t₂, .cons h₃ t₃ =>
    .cons (H _ _ _ _ h₁ h₂ h₃) (forall₂_triple H t₁ t₂ t₃)

/-- **A face of a record is a face of an open state on a second record** with the same walk and readings, the same
legs of its items and the same content. -/
theorem FaceMatch.transfer {K : RecordKit} {r r' : Record} {nm : Naming} {Dt : Type} {m : ℕ} {e : Dt ≃ Fin m}
    {entry : Dt → Dt → List (Sum ℕ ℕ)} {ltr : ℕ → Letter} {f f' : List ℕ × List (List RItem) × ℕ} {ds : List Dt}
    {Rm : List ℕ → ℂ} {rd : List (Sum ℕ ℕ)} (h : FaceMatch K r nm e entry ltr f ds Rm rd) (h₁ : f'.1 = f.1)
    (h₂ : f'.2.1 = f.2.1) (hl : ∀ its ∈ f.2.1, readingLegs r'.program nm its = readingLegs r.program nm its)
    (hc : ∀ l, contentMap K r' f'.2.2 l = contentMap K r f.2.2 l) :
    FaceMatch K r' nm e entry ltr f' ds Rm rd := by
  have hR : readingLegs r'.program nm (Record.faceReading f') = readingLegs r.program nm (Record.faceReading f) := by
    unfold Record.faceReading
    rw [h₂, readingLegs_flatten, readingLegs_flatten]
    congr 1
    exact List.map_congr_left fun its hits => hl its (List.mem_reverse.mp hits)
  obtain ⟨hE, j, t, hds, hrd, hRm⟩ := h
  refine ⟨?_, j, t, by rw [h₁]; exact hds, by rw [hR]; exact hrd, fun l hv => ?_⟩
  · rw [h₁, h₂]
    refine (forall₂_and_right hE (Q := fun its => readingLegs r'.program nm its = readingLegs r.program nm its)
      hl).imp fun ww its hw => ?_
    rw [hw.2]; exact hw.1
  · rw [hc]
    exact hRm l (by rw [← hR]; exact hv)

/-! ## The record of `D₀` with forms -/

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {Kt : OpenKit} (EK : EntKit Kt) (vcp : PublicExteriorSite (seedGraph x) → VCoupon) (K : RecordKit)
  {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

attribute [local irreducible] rotP pairP halfDegree siteBlacks starts faceStarts

set_option quotPrecheck false in
local notation "𝒲" => (entranceAt C x wt).program

theorem efLength_program : (entranceAt C x wt).program.length = ef_blocksTotal x := by
  rw [efProgram_eq, efLength_flatMap]; rfl

theorem below_sectorTree (s : Bool) (key m o k : ℕ) (hm : 1 ≤ m) (hk : k < m)
    (ho : o + nodesPerSite m ≤ (entranceAt C x wt).program.length) :
    (sectorTreeN C s key m o k).Below (entranceAt C x wt).program.length := by
  have hd : keepDual m o k < (entranceAt C x wt).program.length := by
    unfold keepDual nodesPerSite at *; split_ifs <;> omega
  unfold nodesPerSite at ho
  unfold sectorTreeN
  split_ifs with h1 h0 h2
  · refine ⟨rfl, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> omega
  · exact hd
  · refine ⟨rfl, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> omega
  · refine ⟨by omega, ⟨rfl, fun p hp => ?_⟩, rfl, fun p hp => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> omega

theorem site_lt' (v : PublicExteriorSite (seedGraph x)) :
    siteOffset x v + nodesPerSite (halfDegree x v) ≤ (entranceAt C x wt).program.length := by
  have := ef_siteOffset_add_le x v
  rw [efLength_program]; omega

theorem below_dartTree (d : Fin (board D x).dartCount) (hd : icol x d = false) :
    (dartTree C x wt d).Below (entranceAt C x wt).program.length :=
  below_sectorTree C x wt _ _ _ _ _ (halfDegree_pos x _) (ef_sectorIndex_lt x d hd) (site_lt' C x wt _)

theorem dartKeep_lt' (d : Fin (board D x).dartCount) (hd : icol x d = false) :
    dartKeep x d < (entranceAt C x wt).program.length := by
  have h1 := halfDegree_pos x (dartSite x d)
  have h2 := ef_sectorIndex_lt x d hd
  have h3 := site_lt' C x wt (dartSite x d)
  rw [← ef_dartSite_eq] at h2
  unfold dartKeep keepNode nodesPerSite at *
  split_ifs <;> omega

theorem below_pairTree (dR dL : Fin (board D x).dartCount) (hR : icol x dR = false) (hL : icol x dL = false) :
    (pairTree C x wt dR dL).Below (entranceAt C x wt).program.length :=
  ⟨dartKeep_lt' C x wt dL hL, ⟨⟨dartKeep_lt' C x wt dR hR, ⟨⟨rfl, fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact dartKeep_lt' C x wt dR hR
    · exact dartKeep_lt' C x wt dL hL⟩, below_dartTree C x wt dR hR⟩⟩, below_dartTree C x wt dL hL⟩⟩

theorem below_pairTrees : ∀ u : List (Fin (board D x).dartCount), (∀ d ∈ u, icol x d = false) →
    ∀ t ∈ pairTrees C x wt u, t.Below (entranceAt C x wt).program.length
  | dR :: dL :: l, hu => by
    intro t ht
    simp only [pairTrees, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact below_pairTree C x wt dR dL (hu dR (by simp)) (hu dL (by simp))
    · exact below_pairTrees l (fun d hd => hu d (by simp [hd])) t ht
  | [], _ => by simp [pairTrees]
  | [_], _ => by simp [pairTrees]

theorem below_faceTree (d : Fin (board D x).dartCount) (hd : icol x d = false) :
    (faceTree C x wt d).Below (entranceAt C x wt).program.length := by
  unfold faceTree juxtAll
  cases h : pairTrees C x wt (faceWalk x d).reverse with
  | nil => exact ⟨rfl, fun p hp => by simp at hp⟩
  | cons t ts =>
    have hp := below_pairTrees C x wt (faceWalk x d).reverse
      (fun e he => icol_faceWalk x d hd e (List.mem_reverse.mp he))
    rw [h] at hp
    exact below_foldl_juxt _ ts t (hp t (by simp)) fun u hu => hp u (by simp [hu])

theorem readingLegs_dartItems (more : WordProgram) (nm : Naming) (d : Fin (board D x).dartCount)
    (hd : icol x d = false) :
    readingLegs (𝒲 ++ more) nm (dartItems x d) = readingLegs 𝒲 nm (dartItems x d) := by
  unfold readingLegs
  refine List.flatMap_congr fun it hit => ?_
  have hm := halfDegree_pos x (dartSite x d)
  have hs := site_lt' C x wt (dartSite x d)
  unfold nodesPerSite at hs
  have hk := ef_sectorIndex_lt x d hd
  rw [← ef_dartSite_eq] at hk
  have hlt : it.node < (entranceAt C x wt).program.length := by
    unfold dartItems sectorItems at hit
    simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at hit
    rcases hit with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;> simp only <;> omega
  unfold RItem.legs
  rw [WordProgram.word_append _ _ hlt]

/-- The program of the record of `D₀` with forms: the program of `D₀`, then the leaves of the bank wires. -/
theorem entranceWithForms_program :
    (entranceWithForms C x wt ops B banks).program = 𝒲 ++ banks.map fun b => .letter (K.wire b).1 (K.wire b).2 := by
  obtain ⟨d₀, ds, hS⟩ := faceStarts_cons x
  unfold entranceWithForms
  rw [hS]
  show (facesStep C x wt ops B banks true (d₀ :: ds) (entranceBase C x wt K banks)).1.program = _
  rw [(facesStep_first_val C x wt K ops B banks d₀ ds (entranceBase C x wt K banks)).1.program]
  rfl

theorem efVal_base (t : ETree) (ht : t.Below (entranceAt C x wt).program.length) :
    t.efVal K (entranceBase C x wt K banks).program = t.efVal K 𝒲 :=
  efVal_append K 𝒲 _ t ht

/-- **The faces of the record of `D₀` with forms are the faces of its open state** (Lemma 14.21): as for the record
of `D₀` (`entrance_faces`). -/
theorem entranceWithForms_faces (hK : EntranceFaceKit C x wt EK vcp K) {nm : Naming} (hnm : EntranceNames x nm) :
    ∃ outer inner, (entranceWithForms C x wt ops B banks).faces = outer :: inner ∧
      (∃ ds₀, (entranceState C x wt EK vcp K).pieces = [.face ds₀] ∧
        FaceMatch K (entranceWithForms C x wt ops B banks) nm (sdart x) (entranceState C x wt EK vcp K).frame.dc.entry
          (entranceState C x wt EK vcp K).ltr outer ds₀ (entranceState C x wt EK vcp K).outerMap
          (entranceState C x wt EK vcp K).frame.outerReading) ∧
      ∃ ws : List (WRec (instSeedMap x).D), ws.Perm (entranceState C x wt EK vcp K).whites ∧
        List.Forall₂ (fun f (w : WRec (instSeedMap x).D) =>
          FaceMatch K (entranceWithForms C x wt ops B banks) nm (sdart x)
            (entranceState C x wt EK vcp K).frame.dc.entry
            (entranceState C x wt EK vcp K).ltr f w.ds w.R
            ((entranceState C x wt EK vcp K).frame.dc.reading w.ds)) inner ws := by
  obtain ⟨outer, inner, hF, ⟨ds₀, hp, hO⟩, ws, hperm, hI⟩ := entrance_faces hK hnm
  obtain ⟨d₀, ds, hS⟩ := faceStarts_cons x
  set t₀ := withScalars (faceTree C x wt d₀) (entranceScalars C x wt) with ht₀
  have hout : outerTree C x wt = [t₀] := by unfold outerTree; rw [hS]; rfl
  set rest := facesFrom C x wt (0 + (t₀.emit 0).1.length) ds [] with hrest
  have hfaces : (entranceAt C x wt).faces = ((faceWalk x d₀).map Fin.val, (faceWalk x d₀).map (dartItems x),
      (t₀.emit 0).2) :: rest.1 := by
    show (facesFrom C x wt 0 (faceStarts x) (outerTree C x wt)).1 = _
    rw [hout, hS]; rfl
  have hexprs : (entranceAt C x wt).exprs = (t₀.emit 0).1 ++ rest.2 := by
    show (facesFrom C x wt 0 (faceStarts x) (outerTree C x wt)).2 = _
    rw [hout, hS]; rfl
  rw [hfaces] at hF
  obtain ⟨rfl, rfl⟩ := List.cons.inj hF
  obtain ⟨hext, root, rest₀, hF', hlt, hv, hR⟩ :=
    facesStep_first_val C x wt K ops B banks d₀ ds (entranceBase C x wt K banks)
  have hW : (entranceWithForms C x wt ops B banks).faces = ((faceWalk x d₀).map Fin.val,
      (faceWalk x d₀).map (dartItems x), root) :: rest₀ := by
    unfold entranceWithForms; rw [hS]; exact hF'
  have hprog := entranceWithForms_program C x wt K ops B banks
  have hval : ∀ i, nodeValue K (entranceWithForms C x wt ops B banks) i =
      nodeValue K (facesStep C x wt ops B banks true (d₀ :: ds) (entranceBase C x wt K banks)).1 i := by
    intro i; unfold entranceWithForms; rw [hS]; rfl
  have h₀ := start_props (show d₀ ∈ faceStarts x by rw [hS]; simp)
  have hlegs : ∀ d : Fin (board D x).dartCount, icol x d = false → ∀ its ∈ (faceWalk x d).map (dartItems x),
      readingLegs (entranceWithForms C x wt ops B banks).program nm its = readingLegs 𝒲 nm its := by
    intro d hd its hits
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hits
    rw [hprog]
    exact readingLegs_dartItems C x wt _ nm e (icol_faceWalk x d hd e he)
  refine ⟨_, rest₀, hW, ⟨ds₀, hp, ?_⟩, ws, hperm, ?_⟩
  · refine hO.transfer rfl rfl (hlegs d₀ h₀.1) fun l => ?_
    unfold contentMap
    have hn := nodeValue_emit K (entranceAt C x wt) [] rest.2 t₀ (by rw [hexprs]; simp)
      (plain_withScalars _ _ (plain_faceTree C wt d₀))
    simp only [List.length_nil] at hn
    dsimp only
    rw [hval, hv, hn, efVal_base C x wt K banks _ (below_withScalars _ _ _ (below_faceTree C x wt d₀ h₀.1))]
  · have hlay := facesFrom_layout C wt (0 + (t₀.emit 0).1.length) ds
    have hR' := forall₂_and_right hR (Q := fun d => d ∈ ds) fun _ h => h
    refine forall₂_triple ?_ hR' hlay hI
    intro f' d f w hf' hl hFM
    obtain ⟨⟨ha, hb, -, hc⟩, hd⟩ := hf'
    obtain ⟨pre, post, he, hf⟩ := hl
    have hd' := start_props (show d ∈ faceStarts x by rw [hS]; exact List.mem_cons_of_mem _ hd)
    subst hf
    refine hFM.transfer ha hb (hlegs d hd'.1) fun l => ?_
    unfold contentMap
    rw [show 0 + (t₀.emit 0).1.length + pre.length = ((t₀.emit 0).1 ++ pre).length by simp]
    rw [nodeValue_emit K (entranceAt C x wt) ((t₀.emit 0).1 ++ pre) post (faceTree C x wt d)
      (by rw [hexprs, he]; simp) (plain_faceTree C wt d), hval, hc,
      efVal_base C x wt K banks _ (below_faceTree C x wt d hd'.1)]

end Instance

end SymPlGH.Paper.Section14Record
