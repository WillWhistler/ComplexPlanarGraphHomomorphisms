module

public import SymPlGH.Even.Direct.White.WhitePetalFuseFactors
public import SymPlGH.Even.Direct.IslandWords
public import SymPlGH.Even.Direct.WordProgramNodes

/-!
# The words read by the fusion of a disk

Lemma 14.23 (a writer adds word nodes; the words of a recipe are
concatenated words of earlier addresses). The fusion of a disk reads, besides the words of the ribbons of the disk:
the empty word; the one-letter word of the current of every vacuum, in both orientations; for every word a vacuum may
cross and every current, the input and output words of the transport through the word; for two currents, the word of
the adjoint of their product; and the row word of every coupon of the disk. They are written after the program: first
the atoms (`fuseAtoms`: the empty word and the unflagged one-letter words of the listed letters), then, by `Cat` and
`Dual`, the concatenated word of each key (`fuseMore`, `fuseKeyAddr`). The addresses give the addresses of the fusion
(`ReplayTable.FoldedExtraction.fuseAddrsOf`), and the extended program fits them
(`ReplayTable.FoldedExtraction.fuseFits_more`) when the words of the listed ribbon addresses are old and based at the
source one. The output word of a transport starts with the atom of the transported current, so the new current is its
first piece (`ReplayTable.FoldedExtraction.headOne_fuseKeyAddr_whole`, Lemma 14.34); its input word ends with the atom
of
the current, so the old current is its last piece (`ReplayTable.FoldedExtraction.lastOne_fuseKeyAddr_cut`, Section 14).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- The atoms of the words of the fusion: the empty word and the unflagged one-letter word of every listed letter. -/
def fuseAtoms (vl : List ℕ) : WordProgram := .empty :: vl.map fun M => .letter M false

/-- The address of the unflagged one-letter word of a listed letter, the atoms written after `n` nodes (the empty
word for a letter not listed). -/
def atomAddr (n : ℕ) (vl : List ℕ) (M : ℕ) : ℕ := n + (if M ∈ vl then vl.idxOf M + 1 else 0)

/-- There is one more fusion atom than vacua. -/
theorem length_fuseAtoms (vl : List ℕ) : (fuseAtoms vl).length = vl.length + 1 := by simp [fuseAtoms]

/-- The atoms keep the old words. -/
theorem word_fuseAtoms_old (ws : WordProgram) (vl : List ℕ) {a : ℕ} (ha : a < ws.length) :
    (ws ++ fuseAtoms vl).word a = ws.word a :=
  WordProgram.word_append _ _ ha

/-- The first atom is the empty word. -/
theorem word_fuseAtoms_empty (ws : WordProgram) (vl : List ℕ) : (ws ++ fuseAtoms vl).word ws.length = [] := by
  have hi : ws.length < (ws ++ fuseAtoms vl).length := by simp [fuseAtoms]
  rw [WordProgram.word_node _ hi]
  have : (ws ++ fuseAtoms vl).getD ws.length .empty = .empty := by
    rw [List.getD_eq_getElem _ _ hi,List.getElem_append_right (le_refl _)]
    simp [fuseAtoms]
  rw [this]
  rfl

/-- The atom of a listed letter is its unflagged one-letter word. -/
theorem word_fuseAtoms_letter (ws : WordProgram) {vl : List ℕ} {M : ℕ} (hM : M ∈ vl) :
    (ws ++ fuseAtoms vl).word (atomAddr ws.length vl M) = [(M,false)] := by
  have hlt : vl.idxOf M < vl.length := List.idxOf_lt_length_of_mem hM
  have hi : atomAddr ws.length vl M < (ws ++ fuseAtoms vl).length := by
    simp [atomAddr,fuseAtoms,hM]; omega
  rw [WordProgram.word_node _ hi]
  have : (ws ++ fuseAtoms vl).getD (atomAddr ws.length vl M) .empty = .letter M false := by
    rw [List.getD_eq_getElem _ _ hi,List.getElem_append_right (by simp [atomAddr])]
    simp [fuseAtoms,atomAddr,hM,List.getElem_idxOf hlt]
  rw [this]
  rfl

/-- The atom address is below the bound. -/
theorem atomAddr_lt (n : ℕ) (vl : List ℕ) (M : ℕ) : atomAddr n vl M < n + (vl.length + 1) := by
  unfold atomAddr
  by_cases hM : M ∈ vl
  · have := List.idxOf_lt_length_of_mem hM
    rw [ite_eq_left hM]; omega
  · rw [ite_eq_right hM]; omega

/-- **The keys of the words of the fusion**: the dual of a word, the input and output words of the transport of a
current through the word of a crossing entry, the word of the adjoint of a product of two currents, and a row. -/
inductive FuseWordKey where
  | dualOf (a : ℕ)
  | cut (c : ℕ × Bool) (M : ℕ)
  | whole (c : ℕ × Bool) (M : ℕ)
  | prod (L R : ℕ)
  | row (i : ℕ)
  deriving DecidableEq

/-- The crossing entries: both ends of the listed ribbon addresses and the flagged letters. -/
def fuseEntries (n : ℕ) (vl rs : List ℕ) : List (ℕ × Bool) :=
  rs.flatMap (fun r => [(r,false),(r,true)]) ++ vl.map fun M => (atomAddr n vl M,true)

/-- All keys: the duals of the entries, the transport words of every entry and current, the products and the rows. -/
def fuseKeys (n : ℕ) (vl rs : List ℕ) (nrows : ℕ) : List FuseWordKey :=
  (fuseEntries n vl rs).map (fun c => FuseWordKey.dualOf c.1) ++
    (fuseEntries n vl rs).flatMap (fun c => vl.flatMap fun M => [FuseWordKey.cut c M,FuseWordKey.whole c M]) ++
    vl.flatMap (fun L => vl.map fun R => FuseWordKey.prod L R) ++ (List.range nrows).map FuseWordKey.row

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction)

/-- The letters of the currents of the vacua of both banks. -/
def vacLetters : List ℕ := (T.vacua true ++ T.vacua false).map X.vacLetter

/-- The vacuum letter of a vacuum is a vacuum letter. -/
theorem mem_vacLetters {s : Bool} {ω : ℕ} (hω : ω ∈ T.vacua s) : X.vacLetter ω ∈ X.vacLetters := by
  unfold vacLetters
  cases s
  · exact List.mem_map_of_mem (List.mem_append_right _ hω)
  · exact List.mem_map_of_mem (List.mem_append_left _ hω)

/-- The crossing list of a key, at old addresses and atoms (`w` reads the program with its atoms, written after `n`
nodes). -/
def fuseKeyList (w : ℕ → Word) (n : ℕ) (vl : List ℕ) (rows : List (List (ℕ × Bool))) :
    FuseWordKey → List (ℕ × Bool)
  | .dualOf a => [(a,true)]
  | .cut c M => [c,(atomAddr n vl M,false)]
  | .whole c M => [(atomAddr n vl (X.transported (portWord w c) M),false),c]
  | .prod L R => [(atomAddr n vl (X.productLetter R L),false),(atomAddr n vl L,true),(atomAddr n vl R,true)]
  | .row i => rows.getD i []

variable (ws : WordProgram) (vl rs : List ℕ) (rows : List (List (ℕ × Bool)))

/-- The crossing lists of all keys. -/
def fuseLists : List (List (ℕ × Bool)) :=
  (fuseKeys ws.length vl rs rows.length).map (X.fuseKeyList (ws ++ fuseAtoms vl).word ws.length vl rows)

/-- **The words of the fusion written after the program**: the atoms, then the concatenated words of the keys. -/
def fuseMore : WordProgram :=
  fuseAtoms vl ++ crossNodesSeq id (ws.length + (vl.length + 1)) (X.fuseLists ws vl rs rows)

/-- The address of the word of a key. -/
def fuseKeyAddr (k : FuseWordKey) : ℕ :=
  crossSeqAddress id (ws.length + (vl.length + 1)) (X.fuseLists ws vl rs rows)
    ((fuseKeys ws.length vl rs rows.length).idxOf k)

/-- The address of the word of a crossing entry: the old address or atom, or the dual written for it. -/
def fuseCrossAddr (c : ℕ × Bool) : ℕ := if c.2 then X.fuseKeyAddr ws vl rs rows (.dualOf c.1) else c.1

/-- The addresses of the words a vacuum may cross. -/
def fuseCross : List ℕ := (fuseEntries ws.length vl rs).map (X.fuseCrossAddr ws vl rs rows)

/-- The crossing entry of an address. -/
def fuseEntryOf (x : ℕ) : ℕ × Bool :=
  (((fuseEntries ws.length vl rs).map fun c => (X.fuseCrossAddr ws vl rs rows c,c)).lookup x).getD (0,false)

/-- **The addresses of the fusion** in the extended program. -/
def fuseAddrsOf : FuseAddrs where
  e₀ := ws.length
  letter M b := if b then X.fuseKeyAddr ws vl rs rows (.dualOf (atomAddr ws.length vl M)) else atomAddr ws.length vl M
  transCut x M := X.fuseKeyAddr ws vl rs rows (.cut (X.fuseEntryOf ws vl rs rows x) M)
  transWord x M := X.fuseKeyAddr ws vl rs rows (.whole (X.fuseEntryOf ws vl rs rows x) M)
  prodWord L R := X.fuseKeyAddr ws vl rs rows (.prod L R)

variable {ws vl rs rows}

/-- The crossing lists read only old addresses and atoms. -/
theorem fuseLists_lt (rib : ∀ r ∈ rs, r < ws.length)
    (rowsLt : ∀ row ∈ rows, ∀ c ∈ row, c.1 < ws.length + (vl.length + 1)) :
    ∀ ξ ∈ X.fuseLists ws vl rs rows, ∀ e ∈ ξ.map Prod.fst, e < ws.length + (vl.length + 1) := by
  have entryLt : ∀ c ∈ fuseEntries ws.length vl rs, c.1 < ws.length + (vl.length + 1) := by
    intro c hc
    simp only [fuseEntries,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_cons,List.not_mem_nil,
      or_false] at hc
    rcases hc with ⟨r,hr,rfl | rfl⟩ | ⟨M,hM,rfl⟩
    · have := rib r hr; simp only; omega
    · have := rib r hr; simp only; omega
    · exact atomAddr_lt _ _ _
  intro ξ hξ e he
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hξ
  simp only [fuseKeys,List.mem_append,List.mem_map,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false,
    List.mem_range] at hk
  rcases hk with ((⟨c,hc,rfl⟩ | ⟨c,hc,M,hM,rfl | rfl⟩) | ⟨L,hL,R,hR,rfl⟩) | ⟨i,hi,rfl⟩
  · simp only [fuseKeyList,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at he
    rw [he]; exact entryLt c hc
  · simp only [fuseKeyList,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · exact entryLt c hc
    · exact atomAddr_lt _ _ _
  · simp only [fuseKeyList,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · exact atomAddr_lt _ _ _
    · exact entryLt c hc
  · simp only [fuseKeyList,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl
    · exact atomAddr_lt _ _ _
    · exact atomAddr_lt _ _ _
    · exact atomAddr_lt _ _ _
  · simp only [fuseKeyList] at he
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp he
    have hrow : rows.getD i [] ∈ rows := by
      rw [List.getD_eq_getElem _ _ (by simpa using hi)]
      exact List.getElem_mem _
    exact rowsLt _ hrow c hc

/-- **The word of a key** is the concatenated word of its crossing list, read in the program with its atoms. -/
theorem word_fuseKeyAddr (lt : ∀ ξ ∈ X.fuseLists ws vl rs rows, ∀ e ∈ ξ.map Prod.fst,
      e < ws.length + (vl.length + 1)) {k : FuseWordKey} (hk : k ∈ fuseKeys ws.length vl rs rows.length) :
    (ws ++ X.fuseMore ws vl rs rows).word (X.fuseKeyAddr ws vl rs rows k) =
      crossWord (ws ++ fuseAtoms vl).word (X.fuseKeyList (ws ++ fuseAtoms vl).word ws.length vl rows k) := by
  have len : (ws ++ fuseAtoms vl).length = ws.length + (vl.length + 1) := by simp [length_fuseAtoms]
  have good : ∀ ξ ∈ X.fuseLists ws vl rs rows, ∀ e ∈ ξ.map Prod.fst,
      id e < (ws ++ fuseAtoms vl).length ∧ (ws ++ fuseAtoms vl).word (id e) = (ws ++ fuseAtoms vl).word e :=
    fun ξ hξ e he => ⟨by rw [len]; exact lt ξ hξ e he,rfl⟩
  have hidx : (X.fuseLists ws vl rs rows)[(fuseKeys ws.length vl rs rows.length).idxOf k]? =
      some (X.fuseKeyList (ws ++ fuseAtoms vl).word ws.length vl rows k) := by
    have hlt := List.idxOf_lt_length_of_mem hk
    simp only [fuseLists,List.getElem?_map,List.getElem?_eq_getElem hlt,List.getElem_idxOf hlt,Option.map_some]
  have := word_crossNodesSeq (ws ++ fuseAtoms vl).word id (X.fuseLists ws vl rs rows) (ws ++ fuseAtoms vl) good _ _
    hidx
  rw [len] at this
  simpa [fuseMore,fuseKeyAddr,List.append_assoc] using this

/-- **The output word of the transport of a current through an entry has the transported current as its first piece**
(Lemma 14.34): the crossing list of its key starts with the unflagged atom of the transported current. -/
theorem headOne_fuseKeyAddr_whole {c : ℕ × Bool} {M : ℕ}
    (hk : FuseWordKey.whole c M ∈ fuseKeys ws.length vl rs rows.length)
    (hM : X.transported (portWord (ws ++ fuseAtoms vl).word c) M ∈ vl) :
    HeadOne (ws ++ X.fuseMore ws vl rs rows) (X.fuseKeyAddr ws vl rs rows (.whole c M)) := by
  have len : (ws ++ fuseAtoms vl).length = ws.length + (vl.length + 1) := by simp [length_fuseAtoms]
  have hidx : (X.fuseLists ws vl rs rows)[(fuseKeys ws.length vl rs rows.length).idxOf (.whole c M)]? =
      some ((atomAddr ws.length vl (X.transported (portWord (ws ++ fuseAtoms vl).word c) M), false) :: [c]) := by
    have hlt := List.idxOf_lt_length_of_mem hk
    simp only [fuseLists, List.getElem?_map, List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt, Option.map_some]
    rfl
  have h := headOne_crossNodesSeq id (X.fuseLists ws vl rs rows) (ws ++ fuseAtoms vl) _ _ _ hidx
    (by rw [len]; exact atomAddr_lt _ _ _)
    (by show ((ws ++ fuseAtoms vl).word (atomAddr ws.length vl _)).length = 1; rw [word_fuseAtoms_letter _ hM]; rfl)
  rw [len] at h
  rw [fuseMore, fuseKeyAddr, ← List.append_assoc]
  exact h

/-- **The input word of the transport of a current through an entry has the current as its last piece**
(Section 14): the crossing list of its key ends with the unflagged atom of the current, after the entry. -/
theorem lastOne_fuseKeyAddr_cut {c : ℕ × Bool} {M : ℕ}
    (hk : FuseWordKey.cut c M ∈ fuseKeys ws.length vl rs rows.length) (hc : c.1 < ws.length + (vl.length + 1))
    (hM : M ∈ vl) :
    LastOne (ws ++ X.fuseMore ws vl rs rows) (X.fuseKeyAddr ws vl rs rows (.cut c M)) := by
  have len : (ws ++ fuseAtoms vl).length = ws.length + (vl.length + 1) := by simp [length_fuseAtoms]
  have hidx : (X.fuseLists ws vl rs rows)[(fuseKeys ws.length vl rs rows.length).idxOf (.cut c M)]? =
      some ([c] ++ [(atomAddr ws.length vl M, false)]) := by
    have hlt := List.idxOf_lt_length_of_mem hk
    simp only [fuseLists, List.getElem?_map, List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt, Option.map_some]
    rfl
  have h := lastOne_crossNodesSeq id (X.fuseLists ws vl rs rows) (ws ++ fuseAtoms vl) _ _ _ hidx
    (fun x hx => by rw [List.mem_singleton] at hx; rw [hx, len]; exact hc)
    (by rw [len]; exact atomAddr_lt _ _ _)
    (by show ((ws ++ fuseAtoms vl).word (atomAddr ws.length vl _)).length = 1; rw [word_fuseAtoms_letter _ hM]; rfl)
  rw [len] at h
  rw [fuseMore, fuseKeyAddr, ← List.append_assoc]
  exact h

/-- The words of the program with its atoms survive the words of the keys. -/
theorem word_fuseMore_atoms {a : ℕ} (ha : a < ws.length + (vl.length + 1)) :
    (ws ++ X.fuseMore ws vl rs rows).word a = (ws ++ fuseAtoms vl).word a := by
  rw [fuseMore,← List.append_assoc]
  exact WordProgram.word_append _ _ (by simpa [length_fuseAtoms] using ha)

/-- The fusion entries are below the bound. -/
theorem fuseEntries_lt (rib : ∀ r ∈ rs, r < ws.length) {c : ℕ × Bool} (hc : c ∈ fuseEntries ws.length vl rs) :
    c.1 < ws.length + (vl.length + 1) := by
  simp only [fuseEntries,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_cons,List.not_mem_nil,
    or_false] at hc
  rcases hc with ⟨r,hr,rfl | rfl⟩ | ⟨M,_,rfl⟩
  · have := rib r hr; simp only; omega
  · have := rib r hr; simp only; omega
  · exact atomAddr_lt _ _ _

/-- **The word at the address of a crossing entry** is the word of the entry. -/
theorem word_fuseCrossAddr (rib : ∀ r ∈ rs, r < ws.length)
    (rowsLt : ∀ row ∈ rows, ∀ c ∈ row, c.1 < ws.length + (vl.length + 1)) {c : ℕ × Bool}
    (hc : c ∈ fuseEntries ws.length vl rs) :
    (ws ++ X.fuseMore ws vl rs rows).word (X.fuseCrossAddr ws vl rs rows c) = portWord (ws ++ fuseAtoms vl).word c := by
  obtain ⟨a,b⟩ := c
  cases b with
  | true =>
    have hk : FuseWordKey.dualOf a ∈ fuseKeys ws.length vl rs rows.length := by
      simp only [fuseKeys,List.mem_append,List.mem_map]
      exact Or.inl (Or.inl (Or.inl ⟨(a,true),hc,rfl⟩))
    show (ws ++ X.fuseMore ws vl rs rows).word (X.fuseKeyAddr ws vl rs rows (.dualOf a)) = _
    rw [X.word_fuseKeyAddr (X.fuseLists_lt (fun r hr => rib r hr) rowsLt) hk]
    simp [fuseKeyList,crossWord]
  | false =>
    show (ws ++ X.fuseMore ws vl rs rows).word a = (ws ++ fuseAtoms vl).word a
    rw [X.word_fuseMore_atoms (fuseEntries_lt rib hc)]

/-- A key of a list of pairs has a lookup value that pairs with it in the list. -/
theorem lookup_spec_of_mem {β : Type} {l : List (ℕ × β)} {x : ℕ} (hx : x ∈ l.map Prod.fst) :
    ∃ b, l.lookup x = some b ∧ (x,b) ∈ l := by
  have hs : (l.lookup x).isSome := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact List.lookup_isSome_iff.mpr ⟨p,hp,by simp⟩
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp hs
  refine ⟨b,hb,?_⟩
  obtain ⟨l₁,l₂,rfl,_⟩ := List.lookup_eq_some_iff.mp hb
  simp

/-- The entry of a crossing address is an entry with that address. -/
theorem fuseEntryOf_spec {x : ℕ} (hx : x ∈ X.fuseCross ws vl rs rows) :
    X.fuseEntryOf ws vl rs rows x ∈ fuseEntries ws.length vl rs ∧
      X.fuseCrossAddr ws vl rs rows (X.fuseEntryOf ws vl rs rows x) = x := by
  have hx' : x ∈ ((fuseEntries ws.length vl rs).map fun c => (X.fuseCrossAddr ws vl rs rows c,c)).map Prod.fst := by
    simpa [fuseCross,List.map_map,Function.comp_def] using hx
  obtain ⟨c,hl,hm⟩ := lookup_spec_of_mem hx'
  obtain ⟨c',hc',e⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1,rfl⟩ := e
  simp only [fuseEntryOf,hl,Option.getD_some]
  exact ⟨hc',e1⟩

/-- A listed letter is the letter of a vacuum. -/
theorem vacLetters_vacuum {M : ℕ} (hM : M ∈ X.vacLetters) : ∃ s, ∃ ω ∈ T.vacua s, X.vacLetter ω = M := by
  simp only [vacLetters,List.mem_map,List.mem_append] at hM
  obtain ⟨ω,hω | hω,rfl⟩ := hM
  · exact ⟨true,ω,hω,rfl⟩
  · exact ⟨false,ω,hω,rfl⟩

/-- The words of the crossing entries are old and based at the source one. -/
theorem fuseEntries_old (rib : ∀ r ∈ rs, r < ws.length ∧ (∀ a ∈ ws.word r, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (ws.word r)) {c : ℕ × Bool} (hc : c ∈ fuseEntries ws.length X.vacLetters rs) :
    (∀ a ∈ portWord (ws ++ fuseAtoms X.vacLetters).word c, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (portWord (ws ++ fuseAtoms X.vacLetters).word c) := by
  simp only [fuseEntries,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_cons,List.not_mem_nil,
    or_false] at hc
  rcases hc with ⟨r,hr,rfl | rfl⟩ | ⟨M,hM,rfl⟩
  · obtain ⟨lt,old,based⟩ := rib r hr
    show (∀ a ∈ (ws ++ fuseAtoms X.vacLetters).word r, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 ((ws ++ fuseAtoms X.vacLetters).word r)
    rw [word_fuseAtoms_old _ _ lt]
    exact ⟨old,based⟩
  · obtain ⟨lt,old,based⟩ := rib r hr
    show (∀ a ∈ WordNode.dualWord ((ws ++ fuseAtoms X.vacLetters).word r), a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (WordNode.dualWord ((ws ++ fuseAtoms X.vacLetters).word r))
    rw [word_fuseAtoms_old _ _ lt]
    exact ⟨T.old_dualWord old,pathChain_dualWord T.letterPath _ based⟩
  · obtain ⟨s,ω,hω,rfl⟩ := X.vacLetters_vacuum hM
    have e : portWord (ws ++ fuseAtoms X.vacLetters).word (atomAddr ws.length X.vacLetters (X.vacLetter ω),true) =
        [(X.vacLetter ω,true)] := by
      show WordNode.dualWord ((ws ++ fuseAtoms X.vacLetters).word (atomAddr ws.length X.vacLetters (X.vacLetter ω))) = _
      rw [word_fuseAtoms_letter _ hM]
      rfl
    rw [e]
    refine ⟨?_,?_⟩
    · intro a ha
      rw [List.mem_singleton] at ha
      rw [ha]
      exact X.letterOld s ω hω
    · simp [PathChain,letterPathOf,X.vacBased s ω hω]

/-- **The extended program fits the addresses of the fusion** (Section 14), when the words of the listed ribbon
addresses are old and based at the source one. -/
theorem fuseFits_more (rib : ∀ r ∈ rs, r < ws.length ∧ (∀ a ∈ ws.word r, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (ws.word r))
    (rowsLt : ∀ row ∈ rows, ∀ c ∈ row, c.1 < ws.length + (X.vacLetters.length + 1)) :
    T.FuseFits X (X.fuseAddrsOf ws X.vacLetters rs rows) (ws ++ X.fuseMore ws X.vacLetters rs rows)
      (X.fuseCross ws X.vacLetters rs rows) := by
  have ribLt : ∀ r ∈ rs, r < ws.length := fun r hr => (rib r hr).1
  have lt := X.fuseLists_lt (vl := X.vacLetters) (rows := rows) ribLt rowsLt
  have letterF : ∀ s, ∀ ω ∈ T.vacua s, (ws ++ X.fuseMore ws X.vacLetters rs rows).word
      (atomAddr ws.length X.vacLetters (X.vacLetter ω)) = [(X.vacLetter ω,false)] := by
    intro s ω hω
    rw [X.word_fuseMore_atoms (atomAddr_lt _ _ _),word_fuseAtoms_letter _ (X.mem_vacLetters hω)]
  have entryLetter : ∀ s, ∀ ω ∈ T.vacua s, (atomAddr ws.length X.vacLetters (X.vacLetter ω),true) ∈
      fuseEntries ws.length X.vacLetters rs := by
    intro s ω hω
    simp only [fuseEntries,List.mem_append,List.mem_map]
    exact Or.inr ⟨X.vacLetter ω,X.mem_vacLetters hω,rfl⟩
  have letterT : ∀ s, ∀ ω ∈ T.vacua s, (ws ++ X.fuseMore ws X.vacLetters rs rows).word
      (X.fuseCrossAddr ws X.vacLetters rs rows (atomAddr ws.length X.vacLetters (X.vacLetter ω),true)) =
      [(X.vacLetter ω,true)] := by
    intro s ω hω
    rw [X.word_fuseCrossAddr ribLt rowsLt (entryLetter s ω hω)]
    simp [portWord,word_fuseAtoms_letter _ (X.mem_vacLetters hω),WordNode.dualWord]
  -- the word of a crossing address, through its entry
  have crossWord' : ∀ x ∈ X.fuseCross ws X.vacLetters rs rows,
      (ws ++ X.fuseMore ws X.vacLetters rs rows).word x =
        portWord (ws ++ fuseAtoms X.vacLetters).word (X.fuseEntryOf ws X.vacLetters rs rows x) := by
    intro x hx
    obtain ⟨hc,e⟩ := X.fuseEntryOf_spec hx
    conv_lhs => rw [← e]
    exact X.word_fuseCrossAddr ribLt rowsLt hc
  -- an atom of a transported or product current is its letter
  have atomOf : ∀ s, ∀ ω ∈ T.vacua s, (ws ++ fuseAtoms X.vacLetters).word
      (atomAddr ws.length X.vacLetters (X.vacLetter ω)) = [(X.vacLetter ω,false)] :=
    fun s ω hω => word_fuseAtoms_letter _ (X.mem_vacLetters hω)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · -- the empty word
    show (ws ++ X.fuseMore ws X.vacLetters rs rows).word ws.length = []
    rw [X.word_fuseMore_atoms (by omega),word_fuseAtoms_empty]
  · intro s ω hω b
    cases b with
    | false => exact letterF s ω hω
    | true => exact letterT s ω hω
  · intro x hx
    rw [crossWord' x hx]
    exact X.fuseEntries_old rib (X.fuseEntryOf_spec hx).1
  · intro s ω hω
    exact List.mem_map_of_mem (entryLetter s ω hω)
  · intro x hx s ω hω
    obtain ⟨hc,_⟩ := X.fuseEntryOf_spec hx
    obtain ⟨old,based⟩ := X.fuseEntries_old rib hc
    obtain ⟨hω',lω'⟩ := X.transportMem s ω hω _ old based
    have hk : FuseWordKey.cut (X.fuseEntryOf ws X.vacLetters rs rows x) (X.vacLetter ω) ∈
        fuseKeys ws.length X.vacLetters rs rows.length := by
      simp only [fuseKeys,List.mem_append,List.mem_flatMap,List.mem_cons]
      exact Or.inl (Or.inl (Or.inr ⟨_,hc,X.vacLetter ω,X.mem_vacLetters hω,Or.inl rfl⟩))
    show (ws ++ X.fuseMore ws X.vacLetters rs rows).word (X.fuseKeyAddr ws X.vacLetters rs rows _) = _
    rw [X.word_fuseKeyAddr lt hk,crossWord' x hx]
    simp only [fuseKeyList,crossWord,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    congr 1
    show (ws ++ fuseAtoms X.vacLetters).word (atomAddr ws.length X.vacLetters _) = _
    rw [atomOf s ω hω]
  · intro x hx s ω hω
    obtain ⟨hc,_⟩ := X.fuseEntryOf_spec hx
    obtain ⟨old,based⟩ := X.fuseEntries_old rib hc
    obtain ⟨hω',lω'⟩ := X.transportMem s ω hω _ old based
    have hk : FuseWordKey.whole (X.fuseEntryOf ws X.vacLetters rs rows x) (X.vacLetter ω) ∈
        fuseKeys ws.length X.vacLetters rs rows.length := by
      simp only [fuseKeys,List.mem_append,List.mem_flatMap,List.mem_cons]
      exact Or.inl (Or.inl (Or.inr ⟨_,hc,X.vacLetter ω,X.mem_vacLetters hω,Or.inr (Or.inl rfl)⟩))
    show (ws ++ X.fuseMore ws X.vacLetters rs rows).word (X.fuseKeyAddr ws X.vacLetters rs rows _) = _
    rw [X.word_fuseKeyAddr lt hk,crossWord' x hx]
    simp only [fuseKeyList,crossWord,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    have e1 : portWord (ws ++ fuseAtoms X.vacLetters).word
        (atomAddr ws.length X.vacLetters (X.transported (portWord (ws ++ fuseAtoms X.vacLetters).word
          (X.fuseEntryOf ws X.vacLetters rs rows x)) (X.vacLetter ω)),false) =
        [(X.transported (portWord (ws ++ fuseAtoms X.vacLetters).word (X.fuseEntryOf ws X.vacLetters rs rows x))
          (X.vacLetter ω),false)] := by
      show (ws ++ fuseAtoms X.vacLetters).word (atomAddr ws.length X.vacLetters _) = _
      rw [← lω',atomOf s _ hω',lω']
    rw [e1]
    rfl
  · intro s ωL hL ωR hR
    obtain ⟨hC,lC⟩ := X.productMem s ωR hR ωL hL
    have hk : FuseWordKey.prod (X.vacLetter ωL) (X.vacLetter ωR) ∈ fuseKeys ws.length X.vacLetters rs rows.length := by
      simp only [fuseKeys,List.mem_append,List.mem_flatMap,List.mem_map]
      exact Or.inl (Or.inr ⟨_,X.mem_vacLetters hL,_,X.mem_vacLetters hR,rfl⟩)
    show (ws ++ X.fuseMore ws X.vacLetters rs rows).word (X.fuseKeyAddr ws X.vacLetters rs rows _) = _
    rw [X.word_fuseKeyAddr lt hk]
    simp only [fuseKeyList,crossWord,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    have eC : (ws ++ fuseAtoms X.vacLetters).word
        (atomAddr ws.length X.vacLetters (X.productLetter (X.vacLetter ωR) (X.vacLetter ωL))) =
        [(X.productLetter (X.vacLetter ωR) (X.vacLetter ωL),false)] := by
      rw [← lC,atomOf s _ hC]
    simp [portWord,eC,atomOf s ωL hL,atomOf s ωR hR,WordNode.dualWord]
  · -- the transported current is the first piece of the output word
    intro x hx s ω hω
    obtain ⟨hc,_⟩ := X.fuseEntryOf_spec hx
    obtain ⟨old,based⟩ := X.fuseEntries_old rib hc
    obtain ⟨hω',lω'⟩ := X.transportMem s ω hω _ old based
    have hk : FuseWordKey.whole (X.fuseEntryOf ws X.vacLetters rs rows x) (X.vacLetter ω) ∈
        fuseKeys ws.length X.vacLetters rs rows.length := by
      simp only [fuseKeys,List.mem_append,List.mem_flatMap,List.mem_cons]
      exact Or.inl (Or.inl (Or.inr ⟨_,hc,X.vacLetter ω,X.mem_vacLetters hω,Or.inr (Or.inl rfl)⟩))
    exact X.headOne_fuseKeyAddr_whole hk (lω' ▸ X.mem_vacLetters hω')
  · -- the current is the last piece of the input word
    intro x hx s ω hω
    obtain ⟨hc,_⟩ := X.fuseEntryOf_spec hx
    have hk : FuseWordKey.cut (X.fuseEntryOf ws X.vacLetters rs rows x) (X.vacLetter ω) ∈
        fuseKeys ws.length X.vacLetters rs rows.length := by
      simp only [fuseKeys,List.mem_append,List.mem_flatMap,List.mem_cons]
      exact Or.inl (Or.inl (Or.inr ⟨_,hc,X.vacLetter ω,X.mem_vacLetters hω,Or.inl rfl⟩))
    exact X.lastOne_fuseKeyAddr_cut hk (fuseEntries_lt ribLt hc) (X.mem_vacLetters hω)

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct
