module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupChainSegs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexTraceTags

/-!
# The segments of the contents after the clearing (Theorem 14.10, Lemma 14.23)

The cups of the atoms of a face, placed one after the other on its old content (`cupChainData`), keep the invariant
of the segments of the target (`SegInv`), and the segments follow the atoms (`AtomShapes`): every old atom gives the
segments of the ports of its items, at its old letters, and every cup the two halves of the cup at the place of its
two halves (`seg_main`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-- The shape of a segment: its port, where it comes from, its place in the first target. -/
abbrev SegShape := (ℕ × Bool) × Option (ℕ × Bool × ℕ) × ℕ

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (ws : WordProgram)

/-- The shapes of the segments of the ports `ps` of the first target, from its place `j`. -/
def oldShapes (ps : List (ℕ × Bool)) (j : ℕ) : List SegShape :=
  (virtSegs (Cat.plusProgram ws) ps j).map TgtSeg.shape

/-- **The segments follow the atoms**, along the items of the old atoms: an old atom spelled by the items `l` gives the segments of their ports at its
old letters; a cup at a gap gives its first half and its second half, the cup `k` of the chain. -/
inductive AtomShapes : List CAtom → List (List Item) → ℕ → ℕ → List SegShape → Prop
  | nil (j k : ℕ) : AtomShapes [] [] j k []
  | gapNone (A : List CAtom) (its : List (List Item)) (j k : ℕ) (S : List SegShape) : AtomShapes A its j k S →
      AtomShapes (.gapM none :: A) its j k S
  | old (it : RItem) (inv : Bool) (l : List Item) (A : List CAtom) (its : List (List Item)) (j k : ℕ)
      (S : List SegShape) :
      itemsWord ws l = (CAtom.old it inv).word ws → (∀ i ∈ l, i.InProgram ws) →
      AtomShapes A its (j + (CAtom.old it inv).flen Cat ws) k S →
      AtomShapes (.old it inv :: A) (l :: its) j k (oldShapes Cat ws (Cat.ports ws l) j ++ S)
  | cup (P ℓ : ℕ) (A : List CAtom) (its : List (List Item)) (j k : ℕ) (S : List SegShape) : P < ws.length →
      AtomShapes A its j (k + 1) S →
      AtomShapes (.cupA P :: .gapM (some P) :: .cupB P :: A) its j k
        (((Cat.flatAddr ws P, false), some (ℓ, false, k), 0) :: ((Cat.flatAddr ws P, true), some (ℓ, true, k), 0) :: S)

section Lens

variable {Cat ws}

theorem portWordAt_emptyAddr_length : (portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false)).length = 0 := by
  simp [portWordAt, Cat.word_emptyAddr ws]

theorem virtSegs_append (W : WordProgram) : ∀ (ps ps' : List (ℕ × Bool)) (j : ℕ),
    virtSegs W (ps ++ ps') j = virtSegs W ps j ++ virtSegs W ps' (j + (ps.map fun π => (W.word π.1).length).sum)
  | [], ps', j => by simp [virtSegs]
  | π :: ps, ps', j => by
    simp only [List.cons_append, virtSegs, virtSegs_append W ps ps', List.map_cons, List.sum_cons, Nat.add_assoc]

theorem length_virtSegs (W : WordProgram) : ∀ (ps : List (ℕ × Bool)) (j : ℕ), (virtSegs W ps j).length = ps.length
  | [], _ => rfl
  | π :: ps, j => by simp [virtSegs, length_virtSegs W ps]

/-- The letters of the ports of items are the letters of their string. -/
theorem portsLen_items (l : List Item) (hl : ∀ it ∈ l, it.InProgram ws) :
    ((Cat.ports ws l).map fun π => ((Cat.plusProgram ws).word π.1).length).sum = flatLenItems (Cat := Cat) (ws := ws) l := by
  have h₁ := runTgt_idPorts_items_length (Cat := Cat) (ws := ws) l hl 0
  have h₂ := runTgt_idPorts_relabel (Cat := Cat) (ws := ws) (Cat.plusProgram ws) portWordAt_emptyAddr_length
    (virtSegs (Cat.plusProgram ws) (Cat.ports ws l) 0) 0
  rw [virtSegs_port] at h₂
  rw [h₂, length_flatMap_segLetters] at h₁
  rw [← h₁]
  have e := congrArg (List.map fun π : ℕ × Bool => ((Cat.plusProgram ws).word π.1).length)
    (relabelSegs_port (virtSegs (Cat.plusProgram ws) (Cat.ports ws l) 0) 0)
  rw [virtSegs_port] at e
  simp only [List.map_map, Function.comp_def] at e
  rw [e]

end Lens

/-! ## The cups of the atoms, placed -/

section Go

variable {Cat ws} (Q : ℕ) (E₀ : CExpr Pd.R.signature)
  (hE : portOccs (Cat.plusProgram ws) Q (Cat.emptyAddr ws, false) = [])
include hE

/-- **The cups of a list of atoms placed one after the other keep the segments**, following the atoms. -/
theorem seg_go : ∀ (B : List CAtom), Cupped B → (∀ a ∈ B, a.isCorner = false) →
    (∀ P, CAtom.cupA P ∈ B → P < ws.length ∧ ws.word P ≠ []) →
    ∀ (Afull : List CAtom) (itsF : List (List Item)) (ssp : List PlusCatalogue.CupData) (Ip : List Item) (its : List (List Item)) (j k : ℕ)
      (segs : List TgtSeg) (Sd : List SegShape),
      List.Forall₂ (fun (a : CAtom) (l : List Item) => itemsWord ws l = a.word ws) (cleanA B) its →
      (∀ it ∈ Ip, it.InProgram ws ∧ it.word ws ≠ []) → (∀ l ∈ its, ∀ it ∈ l, it.InProgram ws ∧ it.word ws ≠ []) →
      ((ssp = [] ∧ segs = virtSegs (Cat.plusProgram ws) (Cat.ports ws (Ip ++ its.flatten)) 0) ∨
        SegInv (Cat.plusProgram ws) Q E₀ (Cat.chainE ws E₀ ssp) segs) →
      segs.map TgtSeg.port = Cat.ports ws (Ip ++ its.flatten) →
      segs.map TgtSeg.shape = Sd ++ oldShapes Cat ws (Cat.ports ws its.flatten) j →
      (∀ S', AtomShapes Cat ws B its j k S' → AtomShapes Cat ws Afull itsF 0 0 (Sd ++ S')) →
      ∃ segs' : List TgtSeg,
        ((ssp ++ cupChainData Cat ws (Ip ++ its.flatten) (atomCups ws B (itemsWord ws Ip).length) = [] ∧
            segs' = virtSegs (Cat.plusProgram ws) (Cat.ports ws (Ip ++ its.flatten)) 0) ∨
          SegInv (Cat.plusProgram ws) Q E₀
            (Cat.chainE ws E₀ (ssp ++ cupChainData Cat ws (Ip ++ its.flatten)
              (atomCups ws B (itemsWord ws Ip).length))) segs') ∧
        AtomShapes Cat ws Afull itsF 0 0 (segs'.map TgtSeg.shape)
  | _, .nil, _, _, Afull, itsF, ssp, Ip, its, j, k, segs, Sd, hf, _, _, hst, _, hsh, hc => by
    cases hf
    refine ⟨segs, ?_, ?_⟩
    · simpa [atomCups, cupChainData] using hst
    · rw [hsh]; simpa [oldShapes, virtSegs, PlusCatalogue.ports] using hc [] (AtomShapes.nil j k)
  | _, .corner c A h, hc, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
    absurd (hc _ List.mem_cons_self) (by simp [CAtom.isCorner])
  | _, .gapNone A h, hco, hP, Afull, itsF, ssp, Ip, its, j, k, segs, Sd, hf, hIp, hits, hst, hpt, hsh, hc => by
    have hf' : List.Forall₂ (fun (a : CAtom) (l : List Item) => itemsWord ws l = a.word ws) (cleanA A) its := by
      simpa [cleanA, List.filter_cons, CAtom.kept] using hf
    have := seg_go A h (fun a ha => hco a (List.mem_cons_of_mem _ ha)) (fun P hm => hP P (List.mem_cons_of_mem _ hm))
      Afull itsF ssp Ip its j k segs Sd hf' hIp hits hst hpt hsh
      (fun S' h' => hc S' (AtomShapes.gapNone A its j k S' h'))
    simpa [atomCups, CAtom.word] using this
  | _, .old it inv A h, hco, hP, Afull, itsF, ssp, Ip, its, j, k, segs, Sd, hf, hIp, hits, hst, hpt, hsh, hc => by
    simp only [cleanA, List.filter_cons, CAtom.kept, ite_true] at hf
    cases hf with
    | cons hl hf' =>
      rename_i l its'
      have hInl : ∀ i ∈ l, i.InProgram ws := fun i hi => (hits l List.mem_cons_self i hi).1
      have hlen : ((Cat.ports ws l).map fun π => ((Cat.plusProgram ws).word π.1).length).sum =
          (CAtom.old it inv).flen Cat ws := by
        rw [portsLen_items l hInl]; simp only [flatLenItems, hl, CAtom.flen]
      have e₂ : Ip ++ (l :: its').flatten = (Ip ++ l) ++ its'.flatten := by simp
      have hsh' : segs.map TgtSeg.shape = (Sd ++ oldShapes Cat ws (Cat.ports ws l) j) ++
          oldShapes Cat ws (Cat.ports ws its'.flatten) (j + (CAtom.old it inv).flen Cat ws) := by
        rw [hsh, List.append_assoc]
        congr 1
        unfold oldShapes
        rw [← List.map_append, ← hlen, ← virtSegs_append]
        simp [PlusCatalogue.ports]
      have ih := seg_go A h (fun a ha => hco a (List.mem_cons_of_mem _ ha))
        (fun P hm => hP P (List.mem_cons_of_mem _ hm)) Afull itsF ssp (Ip ++ l) its' (j + (CAtom.old it inv).flen Cat ws) k
        segs (Sd ++ oldShapes Cat ws (Cat.ports ws l) j) hf'
        (fun i hi => by
          rcases List.mem_append.mp hi with hi | hi
          · exact hIp i hi
          · exact hits l List.mem_cons_self i hi)
        (fun l' hl' => hits l' (List.mem_cons_of_mem _ hl'))
        (by rw [← e₂]; exact hst) (by rw [← e₂]; exact hpt) hsh'
        (fun S' h' => by rw [List.append_assoc]; exact hc _ (AtomShapes.old it inv l A its' j k S' hl hInl h'))
      have e₁ : (itemsWord ws (Ip ++ l)).length = (itemsWord ws Ip).length + ((CAtom.old it inv).word ws).length := by
        rw [← hl]; simp [itemsWord]
      simp only [atomCups, ← e₁, e₂]
      exact ih
  | _, .cup P A h, hco, hP, Afull, itsF, ssp, Ip, its, j, k, segs, Sd, hf, hIp, hits, hst, hpt, hsh, hc => by
    obtain ⟨hPl, hPne⟩ := hP P List.mem_cons_self
    have hf' : List.Forall₂ (fun (a : CAtom) (l : List Item) => itemsWord ws l = a.word ws) (cleanA A) its := by
      simpa [cleanA, List.filter_cons, CAtom.kept] using hf
    set W := Cat.plusProgram ws
    set sd : PlusCatalogue.CupData := (Cat.ports ws Ip, (Cat.flatAddr ws P, false), Cat.ports ws its.flatten)
    have hsplit : splitItems ws (itemsWord ws Ip).length (Ip ++ its.flatten) = some (Ip, its.flatten) :=
      splitItems_boundary ws Ip its.flatten fun it hi => (hIp it hi).2
    have hcups : atomCups ws (CAtom.cupA P :: CAtom.gapM (some P) :: CAtom.cupB P :: A) (itemsWord ws Ip).length =
        ((itemsWord ws Ip).length, P) ::
          atomCups ws A ((itemsWord ws Ip).length + (ws.word P).length + (WordNode.dualWord (ws.word P)).length) := by
      simp [atomCups, CAtom.word]
    have hdata : cupChainData Cat ws (Ip ++ its.flatten)
        (atomCups ws (CAtom.cupA P :: CAtom.gapM (some P) :: CAtom.cupB P :: A) (itemsWord ws Ip).length) =
        sd :: cupChainData Cat ws ((Ip ++ [Item.node P false, Item.node P true]) ++ its.flatten)
          (atomCups ws A (itemsWord ws (Ip ++ [Item.node P false, Item.node P true])).length) := by
      rw [hcups]
      simp only [cupChainData, hsplit]
      congr 2
      simp [itemsWord, Item.word, Nat.add_assoc]
    have hAB : segs.map TgtSeg.port = sd.1 ++ sd.2.2 := by rw [hpt]; simp [sd, PlusCatalogue.ports]
    set L := leafCount (Cat.chainE ws E₀ ssp)
    set lA := leafCount (Cat.idPorts ws sd.1)
    set segs' := stepSegs segs sd.1.length L lA sd.2.1 k
    have hch : Cat.chainE ws E₀ (ssp ++ [sd]) = .comp (Cat.chainE ws E₀ ssp) (Cat.cupStepM ws sd.1 sd.2.1 sd.2.2) :=
      PlusCatalogue.chainE_snoc _ _ _
    have hinv : SegInv W Q E₀ (Cat.chainE ws E₀ (ssp ++ [sd])) segs' := by
      rw [hch]
      rcases hst with ⟨rfl, hv⟩ | hI
      · have e₀ : Cat.chainE ws E₀ [] = E₀ := rfl
        have := segInv_first W Q portWordAt_emptyAddr_length (E := E₀) hAB (y := sd.2.1) rfl hE
          (by rw [hv]; simp [sd, PlusCatalogue.ports]) k
        simpa [segs', L, lA, e₀] using this
      · exact segInv_step W Q portWordAt_emptyAddr_length hAB (y := sd.2.1) rfl hE hI k
    -- the shapes
    have hlenSd : Sd.length = sd.1.length := by
      have h₁ := congrArg List.length hsh
      have h₂ := congrArg List.length hpt
      simp only [List.length_map, List.length_append, oldShapes, length_virtSegs] at h₁ h₂
      simp only [sd, PlusCatalogue.ports, List.flatMap_append, List.length_append] at h₂ ⊢
      simp only [PlusCatalogue.ports] at h₁
      omega
    have htake : (segs.take sd.1.length).map TgtSeg.shape = Sd := by
      rw [List.map_take, hsh, ← hlenSd, List.take_left]
    have hdrop : (segs.drop sd.1.length).map TgtSeg.shape = oldShapes Cat ws (Cat.ports ws its.flatten) j := by
      rw [List.map_drop, hsh, ← hlenSd, List.drop_left]
    set shA : SegShape := ((Cat.flatAddr ws P, false), some (L + lA, false, k), 0)
    set shB : SegShape := ((Cat.flatAddr ws P, true), some (L + lA, true, k), 0)
    have hsh' : segs'.map TgtSeg.shape = (Sd ++ [shA, shB]) ++ oldShapes Cat ws (Cat.ports ws its.flatten) j := by
      simp only [segs', stepSegs, List.map_append, List.map_cons, relabelSegs_shape, htake, hdrop]
      simp [TgtSeg.shape, shA, shB, sd]
    have hpt' : segs'.map TgtSeg.port = Cat.ports ws ((Ip ++ [Item.node P false, Item.node P true]) ++ its.flatten) := by
      have := congrArg (List.map Prod.fst) hsh'
      simp only [List.map_map, Function.comp_def, TgtSeg.shape] at this
      rw [show (fun x : TgtSeg => x.port) = TgtSeg.port from rfl] at this
      rw [this]
      have hSd : Sd.map Prod.fst = Cat.ports ws Ip := by
        have := congrArg (List.map Prod.fst) htake
        simp only [List.map_map, Function.comp_def, TgtSeg.shape] at this
        rw [← this]; exact take_ports hAB
      have hold : (oldShapes Cat ws (Cat.ports ws its.flatten) j).map Prod.fst = Cat.ports ws its.flatten := by
        unfold oldShapes; rw [List.map_map]
        exact virtSegs_port _ _ _
      rw [List.map_append, List.map_append, hSd, hold]
      simp [shA, shB, PlusCatalogue.ports, PlusCatalogue.itemPorts]
    have hIp' : ∀ it ∈ Ip ++ [Item.node P false, Item.node P true], it.InProgram ws ∧ it.word ws ≠ [] := by
      intro it hi
      rcases List.mem_append.mp hi with hi | hi
      · exact hIp it hi
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl
        · exact ⟨hPl, hPne⟩
        · refine ⟨hPl, ?_⟩
          simp only [Item.word]
          intro e
          have := congrArg List.length e
          rw [Decision.Even.Open.length_dualWord] at this
          exact hPne (List.eq_nil_of_length_eq_zero this)
    obtain ⟨segs'', H₁, H₂⟩ := seg_go A h (fun a ha => hco a (by simp [ha])) (fun Q' hQ => hP Q' (by simp [hQ]))
      Afull itsF (ssp ++ [sd]) (Ip ++ [Item.node P false, Item.node P true]) its j (k + 1) segs' (Sd ++ [shA, shB]) hf'
      hIp' hits (Or.inr hinv) hpt' hsh'
      (fun S' h' => by
        have := hc _ (AtomShapes.cup P (L + lA) A its j k S' hPl h')
        simpa [shA, shB] using this)
    have eS : ssp ++ cupChainData Cat ws (Ip ++ its.flatten)
        (atomCups ws (CAtom.cupA P :: CAtom.gapM (some P) :: CAtom.cupB P :: A) (itemsWord ws Ip).length) =
        ssp ++ [sd] ++ cupChainData Cat ws ((Ip ++ [Item.node P false, Item.node P true]) ++ its.flatten)
          (atomCups ws A (itemsWord ws (Ip ++ [Item.node P false, Item.node P true])).length) := by
      rw [hdata]; simp
    refine ⟨segs'', ?_, H₂⟩
    rcases H₁ with ⟨e, -⟩ | H₁
    · simp at e
    · rw [eS]; exact Or.inr H₁

/-- **The cups of the atoms of a face, placed on its content, keep the segments**, following the atoms. -/
theorem seg_main {A : List CAtom} (hA : Cupped A) (hc : ∀ a ∈ A, a.isCorner = false)
    (hP : ∀ P, CAtom.cupA P ∈ A → P < ws.length ∧ ws.word P ≠ []) {its : List (List Item)}
    (hf : List.Forall₂ (fun (a : CAtom) (l : List Item) => itemsWord ws l = a.word ws) (cleanA A) its)
    (hits : ∀ l ∈ its, ∀ it ∈ l, it.InProgram ws ∧ it.word ws ≠ []) :
    ∃ segs : List TgtSeg,
      ((cupChainData Cat ws its.flatten (atomCups ws A 0) = [] ∧ ∀ s ∈ segs, s.org = none) ∨
        SegInv (Cat.plusProgram ws) Q E₀ (Cat.chainE ws E₀ (cupChainData Cat ws its.flatten (atomCups ws A 0))) segs) ∧
      AtomShapes Cat ws A its 0 0 (segs.map TgtSeg.shape) := by
  obtain ⟨segs, H₁, H₂⟩ := seg_go Q E₀ hE A hA hc hP A its [] [] its 0 0
    (virtSegs (Cat.plusProgram ws) (Cat.ports ws its.flatten) 0) [] hf (by simp) hits (Or.inl ⟨rfl, by simp⟩)
    (by rw [virtSegs_port]; simp) (by simp [oldShapes]) (fun S' h' => by simpa using h')
  refine ⟨segs, ?_, H₂⟩
  rcases H₁ with ⟨e, rfl⟩ | H₁
  · left; exact ⟨by simpa [itemsWord] using e, virtSegs_org _ _ _⟩
  · right; simpa [itemsWord] using H₁

end Go

/-! ## Where the segments stand -/

section Where

variable {Cat ws}

/-- The letters of the ports of a list of shapes. -/
def shapesLen (S : List SegShape) : ℕ := (S.map fun sh => ((Cat.plusProgram ws).word sh.1.1).length).sum

/-- The letters of a list of ports. -/
def portsLen (L : List (ℕ × Bool)) : ℕ := (L.map fun π => ((Cat.plusProgram ws).word π.1).length).sum

theorem shapesLen_append (S T : List SegShape) :
    shapesLen (Cat := Cat) (ws := ws) (S ++ T) = shapesLen (Cat := Cat) (ws := ws) S + shapesLen (Cat := Cat) (ws := ws) T := by
  simp [shapesLen]

theorem portsLen_append (S T : List (ℕ × Bool)) :
    portsLen (Cat := Cat) (ws := ws) (S ++ T) = portsLen (Cat := Cat) (ws := ws) S + portsLen (Cat := Cat) (ws := ws) T := by
  simp [portsLen]

theorem shapesLen_oldShapes (ps : List (ℕ × Bool)) (j : ℕ) :
    shapesLen (Cat := Cat) (ws := ws) (oldShapes Cat ws ps j) = portsLen (Cat := Cat) (ws := ws) ps := by
  unfold shapesLen oldShapes portsLen
  rw [List.map_map]
  have := congrArg (List.map fun π : ℕ × Bool => ((Cat.plusProgram ws).word π.1).length)
    (virtSegs_port (Cat.plusProgram ws) ps j)
  rw [List.map_map] at this
  rw [← this]; rfl

theorem flatW_cup_triple_length (P : ℕ) (hP : P < ws.length) (Y : List CAtom) :
    (Cat.flatW (atomsWord ws (.cupA P :: .gapM (some P) :: .cupB P :: Y))).length =
      ((Cat.plusProgram ws).word (Cat.flatAddr ws P)).length + ((Cat.plusProgram ws).word (Cat.flatAddr ws P)).length +
        (Cat.flatW (atomsWord ws Y)).length := by
  have e := length_portWordAt_flatAddr (Cat := Cat) (ws := ws) hP false
  simp only [portWordAt, Bool.false_eq_true, ↓reduceIte] at e
  simp [atomsWord, CAtom.word, Cat.flatW_append, length_flatW_dualWord, e]
  omega

theorem flatW_old_length (it : RItem) (inv : Bool) (Y : List CAtom) :
    (Cat.flatW (atomsWord ws (.old it inv :: Y))).length = (CAtom.old it inv).flen Cat ws +
      (Cat.flatW (atomsWord ws Y)).length := by
  simp [atomsWord, Cat.flatW_append, CAtom.flen]

theorem oldFlen_cup_triple (P : ℕ) (Y : List CAtom) :
    oldFlen Cat ws (.cupA P :: .gapM (some P) :: .cupB P :: Y) = oldFlen Cat ws Y := by
  simp [oldFlen, cleanA, List.filter_cons, CAtom.kept]

theorem take_map_port_len (W : WordProgram) (S : List TgtSeg) (ps : List (ℕ × Bool)) (h : S.map TgtSeg.port = ps)
    (i : ℕ) : ((S.take i).map fun s => (W.word s.port.1).length) = ((ps.take i).map fun π => (W.word π.1).length) := by
  subst h; simp [List.map_take, List.map_map, Function.comp_def]

theorem shape_split_mid {α : Type} {L S' S₁ S₂ : List α} {x : α} (h : L ++ S' = S₁ ++ x :: S₂) :
    (∃ i, ∃ hi : i < L.length, S₁ = L.take i ∧ x = L[i]) ∨ ∃ S₁', S₁ = L ++ S₁' ∧ S' = S₁' ++ x :: S₂ := by
  rcases List.append_eq_append_iff.mp h with ⟨a', rfl, h'⟩ | ⟨c', rfl, h'⟩
  · exact Or.inr ⟨a', rfl, h'⟩
  · cases c' with
    | nil => exact Or.inr ⟨[], by simp, by simpa using h'.symm⟩
    | cons c c'' =>
      simp only [List.cons_append, List.cons.injEq] at h'
      obtain ⟨rfl, -⟩ := h'
      exact Or.inl ⟨S₁.length, by simp, by simp, by simp⟩

/-- **The two halves of the cup at a gap stand at its place.** -/
theorem atomShapes_cup {A : List CAtom} {its : List (List Item)} {j k : ℕ} {S : List SegShape}
    (h : AtomShapes Cat ws A its j k S) :
    ∀ (X : List CAtom) (P : ℕ) (Y : List CAtom), A = X ++ .cupA P :: .gapM (some P) :: .cupB P :: Y →
    ∃ T₁ ℓ k' T₂, S = T₁ ++ ((Cat.flatAddr ws P, false), some (ℓ, false, k'), 0) ::
        ((Cat.flatAddr ws P, true), some (ℓ, true, k'), 0) :: T₂ ∧
      shapesLen (Cat := Cat) (ws := ws) T₁ = (Cat.flatW (atomsWord ws X)).length := by
  induction h with
  | nil => intro X P Y e; cases X <;> simp at e
  | gapNone A its j k S h ih =>
    intro X P Y e
    rcases X with _ | ⟨b, X⟩
    · simp at e
    · simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨T₁, ℓ, k', T₂, e, hl⟩ := ih X P Y rfl
      exact ⟨T₁, ℓ, k', T₂, e, by simpa [atomsWord, CAtom.word] using hl⟩
  | old it inv l A its j k S hw hin h ih =>
    intro X P Y e
    rcases X with _ | ⟨b, X⟩
    · simp at e
    · simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨T₁, ℓ, k', T₂, rfl, hl⟩ := ih X P Y rfl
      refine ⟨oldShapes Cat ws (Cat.ports ws l) j ++ T₁, ℓ, k', T₂, by simp, ?_⟩
      rw [shapesLen_append, shapesLen_oldShapes, hl, flatW_old_length]
      unfold portsLen
      rw [portsLen_items l hin]
      simp [flatLenItems, hw, CAtom.flen]
  | cup P' ℓ' A its j k S hP' h ih =>
    intro X P Y e
    rcases X with _ | ⟨b, _ | ⟨b', _ | ⟨b'', X⟩⟩⟩
    · simp only [List.nil_append, List.cons.injEq, CAtom.cupA.injEq] at e
      obtain ⟨rfl, -, -, rfl⟩ := e
      exact ⟨[], ℓ', k, S, rfl, by simp [shapesLen, atomsWord, PlusCatalogue.flatW]⟩
    · simp at e
    · simp at e
    · simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      obtain ⟨T₁, ℓ, k', T₂, rfl, hl⟩ := ih X P Y rfl
      refine ⟨((Cat.flatAddr ws P', false), some (ℓ', false, k), 0) ::
        ((Cat.flatAddr ws P', true), some (ℓ', true, k), 0) :: T₁, ℓ, k', T₂, by simp, ?_⟩
      rw [flatW_cup_triple_length P' hP', ← hl]
      simp [shapesLen]
      omega

/-- **Every segment stands at its atom**: a segment of an old atom at the place of its port among the ports of the
items of the atom; a segment of a cup at a gap with its two halves. -/
theorem atomShapes_mem {A : List CAtom} {its : List (List Item)} {j k : ℕ} {S : List SegShape}
    (h : AtomShapes Cat ws A its j k S) :
    ∀ (S₁ S₂ : List SegShape) (sh : SegShape), S = S₁ ++ sh :: S₂ →
      (sh.2.1 = none → ∃ (X : List CAtom) (it : RItem) (inv : Bool) (Y : List CAtom) (l : List Item)
          (L₁ L₂ : List (ℕ × Bool)) (its₁ its₂ : List (List Item)), A = X ++ .old it inv :: Y ∧
          its = its₁ ++ l :: its₂ ∧ portsLen (Cat := Cat) (ws := ws) (Cat.ports ws its₁.flatten) = oldFlen Cat ws X ∧
          itemsWord ws l = (CAtom.old it inv).word ws ∧
          (∀ i ∈ l, i.InProgram ws) ∧ Cat.ports ws l = L₁ ++ sh.1 :: L₂ ∧
          sh.2.2 = j + oldFlen Cat ws X + portsLen (Cat := Cat) (ws := ws) L₁ ∧
          shapesLen (Cat := Cat) (ws := ws) S₁ = (Cat.flatW (atomsWord ws X)).length +
            portsLen (Cat := Cat) (ws := ws) L₁) ∧
      (∀ ℓ hh k', sh.2.1 = some (ℓ, hh, k') → ∃ (X : List CAtom) (P : ℕ) (Y : List CAtom) (T₁ T₂ : List SegShape),
          A = X ++ .cupA P :: .gapM (some P) :: .cupB P :: Y ∧ P < ws.length ∧
          S = T₁ ++ ((Cat.flatAddr ws P, false), some (ℓ, false, k'), 0) ::
            ((Cat.flatAddr ws P, true), some (ℓ, true, k'), 0) :: T₂ ∧
          shapesLen (Cat := Cat) (ws := ws) T₁ = (Cat.flatW (atomsWord ws X)).length ∧
          ((hh = false ∧ S₁ = T₁) ∨ (hh = true ∧ S₁ = T₁ ++ [((Cat.flatAddr ws P, false), some (ℓ, false, k'), 0)]))) := by
  induction h with
  | nil => intro S₁ S₂ sh e; cases S₁ <;> simp at e
  | gapNone A its j k S h ih =>
    intro S₁ S₂ sh e
    obtain ⟨h₁, h₂⟩ := ih S₁ S₂ sh e
    refine ⟨fun hn => ?_, fun ℓ hh k' ho => ?_⟩
    · obtain ⟨X, it, inv, Y, l, L₁, L₂, its₁, its₂, rfl, hits, hpl, hw, hin, hp, hpos, hl⟩ := h₁ hn
      refine ⟨.gapM none :: X, it, inv, Y, l, L₁, L₂, its₁, its₂, rfl, hits, ?_, hw, hin, hp, ?_, ?_⟩
      · rw [hpl]; simp [oldFlen, cleanA, List.filter_cons, CAtom.kept]
      · rw [hpos]; simp [oldFlen, cleanA, List.filter_cons, CAtom.kept]
      · rw [hl]; simp [atomsWord, CAtom.word]
    · obtain ⟨X, P, Y, T₁, T₂, rfl, hP, hS, hl, hc⟩ := h₂ ℓ hh k' ho
      exact ⟨.gapM none :: X, P, Y, T₁, T₂, rfl, hP, hS, by rw [hl]; simp [atomsWord, CAtom.word], hc⟩
  | old it inv l A its j k S hw hin h ih =>
    intro S₁ S₂ sh e
    rcases shape_split_mid e with ⟨i, hi, rfl, rfl⟩ | ⟨S₁', rfl, e'⟩
    · have hi' : i < (virtSegs (Cat.plusProgram ws) (Cat.ports ws l) j).length := by
        simpa [oldShapes] using hi
      have horg := virtSegs_org (Cat.plusProgram ws) (Cat.ports ws l) j _ (List.getElem_mem hi')
      refine ⟨fun _ => ?_, fun ℓ hh k' ho => ?_⟩
      · have hport : (virtSegs (Cat.plusProgram ws) (Cat.ports ws l) j)[i].port = (Cat.ports ws l)[i]'(by
            rw [← virtSegs_port (Cat.plusProgram ws) (Cat.ports ws l) j]; simpa using hi') := by
          have := congrArg (·[i]?) (virtSegs_port (Cat.plusProgram ws) (Cat.ports ws l) j)
          simp only [List.getElem?_map, List.getElem?_eq_getElem hi'] at this
          rw [List.getElem?_eq_getElem] at this
          · simpa using this
        have hlt : i < (Cat.ports ws l).length := by
          rw [← virtSegs_port (Cat.plusProgram ws) (Cat.ports ws l) j]; simpa using hi'
        refine ⟨[], it, inv, A, l, (Cat.ports ws l).take i, (Cat.ports ws l).drop (i + 1), [], its, rfl, rfl,
          by simp [portsLen, PlusCatalogue.ports, oldFlen, cleanA, atomsWord, PlusCatalogue.flatW], hw, hin, ?_, ?_, ?_⟩
        · simp only [oldShapes, List.getElem_map, TgtSeg.shape]
          rw [hport]; simp
        · simp only [oldShapes, List.getElem_map, TgtSeg.shape]
          rw [virtSegs_pos, length_flatMap_segLetters]
          simp only [oldFlen, cleanA, List.filter_nil, atomsWord, List.flatMap_nil, Nat.add_zero, portsLen]
          rw [take_map_port_len _ _ _ (virtSegs_port (Cat.plusProgram ws) (Cat.ports ws l) j)]
          simp [PlusCatalogue.flatW]
        · simp only [oldShapes, List.map_take]
          rw [shapesLen, ← List.map_take, List.map_map]
          simp only [atomsWord, List.flatMap_nil, portsLen]
          have e3 : ((fun sh : SegShape => ((Cat.plusProgram ws).word sh.1.1).length) ∘ TgtSeg.shape) =
              fun s : TgtSeg => ((Cat.plusProgram ws).word s.port.1).length := rfl
          rw [e3, take_map_port_len _ _ _ (virtSegs_port (Cat.plusProgram ws) (Cat.ports ws l) j)]
          simp [PlusCatalogue.flatW]
      · simp only [oldShapes, List.getElem_map, TgtSeg.shape, horg] at ho; cases ho
    · obtain ⟨h₁, h₂⟩ := ih S₁' S₂ sh e'
      refine ⟨fun hn => ?_, fun ℓ hh k' ho => ?_⟩
      · obtain ⟨X, it', inv', Y, l', L₁, L₂, its₁, its₂, rfl, rfl, hpl, hw', hin', hp, hpos, hl⟩ := h₁ hn
        refine ⟨.old it inv :: X, it', inv', Y, l', L₁, L₂, l :: its₁, its₂, rfl, rfl, ?_, hw', hin', hp, ?_, ?_⟩
        · have e : Cat.ports ws (l :: its₁).flatten = Cat.ports ws l ++ Cat.ports ws its₁.flatten := by
            simp [PlusCatalogue.ports]
          rw [e, portsLen_append, hpl]
          unfold portsLen; rw [portsLen_items l hin]
          simp [flatLenItems, hw, oldFlen, cleanA, List.filter_cons, CAtom.kept, atomsWord, Cat.flatW_append, CAtom.flen]
        · rw [hpos]; simp [oldFlen, cleanA, List.filter_cons, CAtom.kept, atomsWord, Cat.flatW_append, CAtom.flen]; omega
        · rw [shapesLen_append, shapesLen_oldShapes, hl, flatW_old_length]
          unfold portsLen; rw [portsLen_items l hin]
          simp [flatLenItems, hw, CAtom.flen]; omega
      · obtain ⟨X, P, Y, T₁, T₂, rfl, hP, hS, hl, hc⟩ := h₂ ℓ hh k' ho
        refine ⟨.old it inv :: X, P, Y, oldShapes Cat ws (Cat.ports ws l) j ++ T₁, T₂, rfl, hP, by rw [hS]; simp, ?_, ?_⟩
        · rw [shapesLen_append, shapesLen_oldShapes, hl, flatW_old_length]
          unfold portsLen; rw [portsLen_items l hin]
          simp [flatLenItems, hw, CAtom.flen]
        · rcases hc with ⟨hb₁, rfl⟩ | ⟨hb₁, rfl⟩
          · exact Or.inl ⟨hb₁, rfl⟩
          · exact Or.inr ⟨hb₁, by simp⟩
  | cup P ℓ A its j k S hP h ih =>
    intro S₁ S₂ sh e
    rcases S₁ with _ | ⟨a, _ | ⟨b, S₁'⟩⟩
    · simp only [List.nil_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine ⟨fun hn => by simp at hn, fun ℓ' hh k' ho => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at ho
      obtain ⟨rfl, rfl, rfl⟩ := ho
      exact ⟨[], P, A, [], S, rfl, hP, rfl, by simp [shapesLen, atomsWord, PlusCatalogue.flatW], Or.inl ⟨rfl, rfl⟩⟩
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      refine ⟨fun hn => by simp at hn, fun ℓ' hh k' ho => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at ho
      obtain ⟨rfl, rfl, rfl⟩ := ho
      exact ⟨[], P, A, [], S, rfl, hP, rfl, by simp [shapesLen, atomsWord, PlusCatalogue.flatW], Or.inr ⟨rfl, rfl⟩⟩
    · simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl, e'⟩ := e
      obtain ⟨h₁, h₂⟩ := ih S₁' S₂ sh e'
      have hlen : shapesLen (Cat := Cat) (ws := ws) [((Cat.flatAddr ws P, false), some (ℓ, false, k), 0),
          ((Cat.flatAddr ws P, true), some (ℓ, true, k), 0)] =
          ((Cat.plusProgram ws).word (Cat.flatAddr ws P)).length + ((Cat.plusProgram ws).word (Cat.flatAddr ws P)).length := by
        simp [shapesLen]
      refine ⟨fun hn => ?_, fun ℓ' hh k' ho => ?_⟩
      · obtain ⟨X, it', inv', Y, l', L₁, L₂, its₁, its₂, rfl, hits, hpl, hw', hin', hp, hpos, hl⟩ := h₁ hn
        refine ⟨.cupA P :: .gapM (some P) :: .cupB P :: X, it', inv', Y, l', L₁, L₂, its₁, its₂, rfl, hits,
          by rw [hpl, oldFlen_cup_triple], hw', hin', hp, ?_, ?_⟩
        · rw [hpos, oldFlen_cup_triple]
        · have e2 : (_ :: _ :: S₁' : List SegShape) = [((Cat.flatAddr ws P, false), some (ℓ, false, k), 0),
              ((Cat.flatAddr ws P, true), some (ℓ, true, k), 0)] ++ S₁' := rfl
          rw [e2, shapesLen_append, hlen, hl, flatW_cup_triple_length P hP]; omega
      · obtain ⟨X, P', Y, T₁, T₂, rfl, hP', hS, hl, hc⟩ := h₂ ℓ' hh k' ho
        refine ⟨.cupA P :: .gapM (some P) :: .cupB P :: X, P', Y,
          ((Cat.flatAddr ws P, false), some (ℓ, false, k), 0) :: ((Cat.flatAddr ws P, true), some (ℓ, true, k), 0) :: T₁,
          T₂, rfl, hP', by rw [hS]; simp, ?_, ?_⟩
        · have e2 : (((Cat.flatAddr ws P, false), some (ℓ, false, k), 0) :: ((Cat.flatAddr ws P, true), some (ℓ, true, k), 0)
              :: T₁ : List SegShape) = [((Cat.flatAddr ws P, false), some (ℓ, false, k), 0),
              ((Cat.flatAddr ws P, true), some (ℓ, true, k), 0)] ++ T₁ := rfl
          rw [e2, shapesLen_append, hlen, hl, flatW_cup_triple_length P hP]
        · rcases hc with ⟨hb₁, rfl⟩ | ⟨hb₁, rfl⟩
          · exact Or.inl ⟨hb₁, rfl⟩
          · exact Or.inr ⟨hb₁, by simp⟩

end Where

end SymPlGH.Paper.Section14Record
