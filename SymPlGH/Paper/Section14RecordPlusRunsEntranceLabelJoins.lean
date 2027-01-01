module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceLabelFaces
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceCover

/-!
# The labels of the letters of the diagram of the entrance, kept by every join

A letter of the content of a face carries the label read off its leaf (`leafLab`, the leaves of the content numbered
from `0`, `lfOf`); a letter `k` of a side of a crossing or of a readout with key `κ` carries the label of the letter `k`
of the port of the node `κ` read as the side reads it (`entLab`). Every join of the diagram of the entrance keeps the
labels (`entrance_join`): inside a content by the labels of its steps; between the target of a content and the
reading of its face, item by item, given that each sector reads the labels of the ports of its items; across a
crossing by the symmetry of the labels under duals; and a readout of the entrance absorbs no crossing.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open SymPlGH.Evaluation.Odd.Record

section Leaves

variable {n : ℕ} {S : CouponSignature n}

/-- **The leaves of an expression at their places**, numbered from `0`. -/
def lfOf (c : CExpr S) (i : ℕ) : Option (CExpr S) := ((leavesFrom c 0).find? fun e => e.1 == i).map Prod.snd

theorem leavesFrom_fst_range' : ∀ (c : CExpr S) (o : ℕ), (leavesFrom c o).map Prod.fst = List.range' o (leafCount c) := by
  intro c
  induction c <;> intro o <;> simp_all [leavesFrom, leafCount]

theorem agreeLf_lfOf (c : CExpr S) : AgreeLf (lfOf c) c 0 := by
  intro e he
  have hnd : ((leavesFrom c 0).map Prod.fst).Nodup := by rw [leavesFrom_fst_range']; exact List.nodup_range'
  cases hf : (leavesFrom c 0).find? (fun e' => e'.1 == e.1) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simp) (hf _ he)
  | some e' =>
    have h1 := List.mem_of_find?_eq_some hf
    have h2 := List.find?_some hf
    simp only [beq_iff_eq] at h2
    have := List.inj_on_of_nodup_map hnd h1 he h2
    simp [lfOf, hf, this]

end Leaves

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)
variable {W : Type} (pl : ℕ × Bool → ℕ → W) (mk : ℕ → W) (none₀ : W)

/-- **The label of a letter of the diagram of a record.** -/
def entLab (r : Record) : WPos → W
  | .content f x => leafLab (lfOf (Record.nodeTagged Cat K r (Record.faceContent r f))) pl mk none₀ x
  | .side κ c k => pl (Cat.flatAddr r.program κ, Record.sideDual r κ c) k

/-- The label of a letter read at a slot of a reading. -/
def slotLab (r : Record) (s : ℕ × ℕ × ℕ) : W := pl (Cat.flatAddr r.program s.1, Record.sideDual r s.1 s.2.1) s.2.2

section Keys

mutual
theorem RTree.keys_crossings : ∀ t : RTree, t.crossingsKN.map Prod.fst = t.crossingsKI.map Prod.fst
  | .equality cs => RForest.keys_crossings cs
  | .crossing _ _ _ c => by simp [RTree.crossingsKN, RTree.crossingsKI, RTree.keys_crossings c]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl

theorem RForest.keys_crossings : ∀ ts : RForest, ts.crossingsKN.map Prod.fst = ts.crossingsKI.map Prod.fst
  | .nil => rfl
  | .cons t rest => by
    simp [RForest.crossingsKN, RForest.crossingsKI, RTree.keys_crossings t, RForest.keys_crossings rest]
end

theorem lookup_isSome {α β : Type} [BEq α] [LawfulBEq α] {a : α} : ∀ {l : List (α × β)}, a ∈ l.map Prod.fst →
    ∃ b, l.lookup a = some b
  | [], h => by simp at h
  | (a', b') :: l, h => by
    by_cases e : a = a'
    · subst e; exact ⟨b', by simp [List.lookup]⟩
    · have : a ∈ l.map Prod.fst := by
        simp only [List.map_cons, List.mem_cons] at h
        rcases h with h | h
        · exact absurd h e
        · exact h
      obtain ⟨b, hb⟩ := lookup_isSome this
      have hne : (a == a') = false := by simp [e]
      exact ⟨b, by simp [List.lookup, hne, hb]⟩

/-- **A crossing has a passage direction.** -/
theorem crossing_inv {r : Record} {κ p : ℕ} (h : (κ, p) ∈ Record.crossingItems r) :
    ∃ inv, (Record.crossingInvs r).lookup κ = some inv := by
  apply lookup_isSome
  have hk : κ ∈ (Record.crossingItems r).map Prod.fst := List.mem_map.mpr ⟨_, h, rfl⟩
  unfold Record.crossingItems at hk
  unfold Record.crossingInvs
  rw [List.map_flatMap] at hk ⊢
  simp only [List.mem_flatMap] at hk ⊢
  obtain ⟨t, ht, hk⟩ := hk
  exact ⟨t, ht, by rw [← RTree.keys_crossings]; exact hk⟩

end Keys

variable {Cat K pl mk none₀}

/-- **The labels across a crossing.** -/
theorem crossing_lab {r : Record} (hs : DualSymm (Cat.plusProgram r.program) pl) {κ p k : ℕ}
    (hp : (κ, p) ∈ Record.crossingItems r) (hκ : κ = p) (hpl : p < r.program.length)
    (hk : k < Record.itemLen Cat r p) :
    entLab Cat K pl mk none₀ r (.side κ 0 k) = entLab Cat K pl mk none₀ r (.side κ 1 (Record.itemLen Cat r p - 1 - k)) := by
  obtain ⟨inv, hinv⟩ := crossing_inv hp
  subst hκ
  have hL : (portWordAt (Cat.plusProgram r.program) (Cat.flatAddr r.program κ, inv)).length = Record.itemLen Cat r κ :=
    length_portWordAt_flatAddr hpl inv
  simp only [entLab, Record.sideDual, hinv]
  have := hs (Cat.flatAddr r.program κ) inv k (by rw [hL]; exact hk)
  rw [this, hL]

section Instance

variable {n : ℕ} {Pr : Presentation n n} {R : ResiduePalette Pr} {D : FramedProductData Pr R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

attribute [local irreducible] rotP pairP halfDegree siteBlacks starts faceStarts

theorem portLetters_flatMap (ws : WordProgram) (g : Fin (board D x).dartCount → List Item) :
    ∀ l : List (Fin (board D x).dartCount),
      portLetters pl (Cat.plusProgram ws) (Cat.ports ws (l.flatMap g)) =
        l.flatMap fun d => portLetters pl (Cat.plusProgram ws) (Cat.ports ws (g d))
  | [] => by simp [portLetters, PlusCatalogue.ports]
  | d :: l => by
    rw [List.flatMap_cons, ports_append', portLetters_append, portLetters_flatMap ws g l, List.flatMap_cons]

/-- **The slots of a face read the labels of the target of its content**, sector by sector. -/
theorem slots_lab {r : Record}
    (hslot : ∀ d : Fin (board D x).dartCount, icol x d = false →
      portLetters pl (Cat.plusProgram r.program) (Cat.ports r.program (dartTail x d)) =
        (dartItems x d).flatMap fun it =>
          (List.range (Record.itemLen Cat r it.node)).map fun k => slotLab Cat pl r (it.key, it.sideCode, k))
    (l : List (Fin (board D x).dartCount)) (hl : ∀ d ∈ l, icol x d = false) :
    ((l.map (dartItems x)).flatten.flatMap fun it =>
      (List.range (Record.itemLen Cat r it.node)).map fun k => (it.key, it.sideCode, k)).map (slotLab Cat pl r) =
      portLetters pl (Cat.plusProgram r.program) (Cat.ports r.program (l.flatMap (dartTail x))) := by
  rw [portLetters_flatMap]
  induction l with
  | nil => simp
  | cons d l ih =>
    rw [List.map_cons, List.flatten_cons, List.flatMap_append, List.map_append, List.flatMap_cons,
      ih (fun e he => hl e (by simp [he])), hslot d (hl d (by simp))]
    congr 1
    rw [List.map_flatMap]
    simp only [List.map_map]
    rfl

variable (hC : EntranceClassWires C)
  (hs : DualSymm (Cat.plusProgram (entranceBase C x wt K banks).program) pl)
  (hD : ∀ q qd, (entranceBase C x wt K banks).program.getD qd .empty = .dual q →
    portLetters pl (Cat.plusProgram (entranceBase C x wt K banks).program)
      (Cat.ports (entranceBase C x wt K banks).program [Item.node q false, Item.node qd false]) =
    capLabels (Cat.plusProgram (entranceBase C x wt K banks).program) pl
      (Cat.flatAddr (entranceBase C x wt K banks).program q, true))
  (hcov : Record.Covered Cat K (entranceWithForms C x wt ops B banks))
  (hM : MkBox Cat pl mk (entranceWithForms C x wt ops B banks))
include hC hs hD hcov hM

/-- **The content of a face with labels.** -/
theorem face_lab {f : ℕ} (hf : f < (entranceWithForms C x wt ops B banks).faces.length) :
    ∃ d₀ ∈ faceStarts x, ((entranceWithForms C x wt ops B banks).faces.getD f ([], [], 0)).2.1 =
        (faceWalk x d₀).map (dartItems x) ∧
      LabOf Cat pl mk none₀ (entranceWithForms C x wt ops B banks).program
        (Record.nodeTagged Cat K (entranceWithForms C x wt ops B banks)
          (Record.faceContent (entranceWithForms C x wt ops B banks) f)) (faceContentItems x d₀) := by
  have h1 := entranceWithForms_faces_lab (none₀ := none₀) C x wt ops B banks hC hs hD hcov hM
  have h2 := ewf_faceShape C x wt ops B banks (K := K)
  obtain ⟨hlt, hsh⟩ := forall₂_get h2 f hf
  refine ⟨_, List.getElem_mem hlt, hsh, ?_⟩
  obtain ⟨hlt1, hn⟩ := forall₂_get h1 f hf
  obtain ⟨⟨-, -, -, c, hc, -⟩, hl⟩ := hn
  have he : Record.nodeTagged Cat K (entranceWithForms C x wt ops B banks)
      (Record.faceContent (entranceWithForms C x wt ops B banks) f) = c := by
    unfold Record.nodeTagged Record.faceContent
    unfold EL at hc
    rw [show ((entranceWithForms C x wt ops B banks).faces.getD f ([], [], 0)) =
      (entranceWithForms C x wt ops B banks).faces.getD f default from rfl, hc]
    rfl
  rw [he]
  exact hl c hc

/-- **Every join of the diagram of the entrance keeps the labels.** -/
theorem entrance_join
    (hslot : ∀ d : Fin (board D x).dartCount, icol x d = false →
      portLetters pl (Cat.plusProgram (entranceWithForms C x wt ops B banks).program)
        (Cat.ports (entranceWithForms C x wt ops B banks).program (dartTail x d)) =
        (dartItems x d).flatMap fun it =>
          (List.range (Record.itemLen Cat (entranceWithForms C x wt ops B banks) it.node)).map fun k =>
            slotLab Cat pl (entranceWithForms C x wt ops B banks) (it.key, it.sideCode, k)) :
    ∀ a b, Record.WJoin Cat K (entranceWithForms C x wt ops B banks) a b →
      entLab Cat K pl mk none₀ (entranceWithForms C x wt ops B banks) a =
        entLab Cat K pl mk none₀ (entranceWithForms C x wt ops B banks) b := by
  set rF := entranceWithForms C x wt ops B banks
  intro a b hab
  cases a with
  | content f y =>
    cases b with
    | content f' y' =>
      obtain ⟨rfl, hf, φ, hj⟩ := hab
      obtain ⟨d₀, -, -, hl⟩ := face_lab (none₀ := none₀) C x wt ops B banks hC hs hD hcov hM hf
      exact (hl.2 0 _ (agreeLf_lfOf _)).1 y y' ⟨φ, hj⟩
    | side κ c k =>
      obtain ⟨hf, j, bb, hz, hsl⟩ := hab
      obtain ⟨d₀, hd₀, hsh, hl⟩ := face_lab (none₀ := none₀) C x wt ops B banks hC hs hD hcov hM hf
      have ht := (hl.2 0 _ (agreeLf_lfOf _)).2
      have hcol := icol_faceWalk x d₀ (start_props hd₀).1
      have hsl' := slots_lab x (r := rF) hslot (faceWalk x d₀).reverse (fun d hd => hcol d (List.mem_reverse.mp hd))
      rw [← faceContentItems_eq x hd₀, ← ht] at hsl'
      have e1 := congrArg (fun l => l[j]?) hsl'
      simp only [List.getElem?_map] at e1
      have hsl2 : (((faceWalk x d₀).reverse.map (dartItems x)).flatten.flatMap fun it =>
          (List.range (Record.itemLen Cat rF it.node)).map fun k => (it.key, it.sideCode, k))[j]? = some (κ, c, k) := by
        rw [← hsl]; unfold Record.readingSlots Record.faceReading; rw [hsh, List.map_reverse]
      have htj : (tgtL (Cat.plusProgram rF.program)
          (Record.nodeTagged Cat K rF (Record.faceContent rF f)) 0)[j]? = some y := by
        simp [tgtL, hz]
      rw [hsl2, htj] at e1
      simp only [Option.map_some, Option.some.injEq] at e1
      exact e1.symm
  | side κ c k =>
    cases b with
    | content _ _ => exact hab.elim
    | side κ' c' k' =>
      obtain ⟨rfl, ⟨p, hp, rfl, rfl, hk, rfl⟩ | ⟨p, dd, hp, -, -, hpair⟩⟩ := hab
      · obtain ⟨v, j, h1, h2, hκ, hpv⟩ := entranceWithForms_crossing C x wt ops B banks hp
        have hpl : p < rF.program.length := by
          rw [ewf_program C x wt ops B banks (K := K)]
          have := siteNode_lt (C := C) (wt := wt) v (j := j) (by unfold nodesPerSite; omega)
          simp [entranceBase]; omega
        exact crossing_lab (by rw [ewf_program C x wt ops B banks (K := K)]; exact hs) hp (hκ.trans hpv.symm) hpl hk
      · obtain ⟨v, -, -, rfl⟩ := entranceWithForms_readout C x wt ops B banks hp
        simp [Record.readoutPairs] at hpair

end Instance

end SymPlGH.Paper.Section14Record
