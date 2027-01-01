module

public import SymPlGH.Paper.Section14RecordPlusCupPorts
public import SymPlGH.Paper.Section14RecordPlusRuns
public import SymPlGH.Even.Direct.RecipeRanges

/-!
# The bends of the expansion carry no colour letter (Section 14.10, Lemma 14.47; proof of Lemma 14.23)

When no letter of a word spelling a letter of the catalogue is a colour letter and no current of a bank is one, no
cup and no cap of the expansion `D⁺` of a well-typed covered record bends a colour letter (`Record.plusWith_bendsGood`):
its ports are flattened nodes, leaves of letters of wires, leaves of currents of banks and their transports, or the
empty node; the colour letters are only crossed, never bent.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

namespace PlusCatalogue

/-- **A port of the program of the expansion carrying no colour letter.** -/
def GoodPort (Cat : PlusCatalogue P) (ws : WordProgram) (p : ℕ × Bool) : Prop :=
  ∀ a ∈ portWordAt (Cat.plusProgram ws) p, Cat.isColour a = false

/-- **No cup and no cap of the expression bends a colour letter.** -/
def BG (Cat : PlusCatalogue P) (ws : WordProgram) : CExpr P.R.signature → Prop
  | .cup w => Cat.GoodPort ws w
  | .cap w => Cat.GoodPort ws w
  | .comp f g => Cat.BG ws f ∧ Cat.BG ws g
  | .tensor f g => Cat.BG ws f ∧ Cat.BG ws g
  | _ => True

namespace BendsG

theorem isColour_flip_f (a : ℕ) (b : Bool) : Cat.isColour (a, b) = Cat.isColour (a, !b) := rfl

variable [hW : Fact (∀ x, ∀ a ∈ Cat.wl x, Cat.isColour a = false)]
  [hB : Fact (∀ M, Cat.bank M → Cat.isColour (M, false) = false)]

theorem goodPort_of_word {q : ℕ} (h : ∀ a ∈ (Cat.plusProgram ws).word q, Cat.isColour a = false) (b : Bool) :
    Cat.GoodPort ws (q, b) := by
  intro a ha
  unfold portWordAt at ha
  cases b
  · exact h a ha
  · obtain ⟨c, hc, e⟩ := mem_dualWord_fst ha
    have := h c hc
    simp only [PlusCatalogue.isColour] at this ⊢
    rw [← e]; exact this

include hW in
theorem good_flatAddr (i : ℕ) (hi : i < ws.length) (b : Bool) : Cat.GoodPort ws (Cat.flatAddr ws i, b) := by
  refine goodPort_of_word (fun a ha => ?_) b
  rw [Cat.word_flatAddr ws i hi, List.mem_flatMap] at ha
  obtain ⟨x, -, hx⟩ := ha
  exact hW.out x a hx

theorem good_leaf {a : Letter} (ha : a ∈ Cat.letters) (hc : Cat.isColour a = false) :
    Cat.GoodPort ws (Cat.leafAddr ws a, false) := by
  refine goodPort_of_word (fun x hx => ?_) false
  rw [Cat.word_leafAddr ws a ha, List.mem_singleton] at hx
  rw [hx]; exact hc

theorem good_empty : Cat.GoodPort ws (Cat.emptyAddr ws, false) := by
  refine goodPort_of_word (fun x hx => ?_) false
  rw [Cat.word_emptyAddr ws] at hx
  cases hx

include hW in
theorem good_ports (l : List Item) (h : ∀ it ∈ l, it.InProgram ws) : ∀ p ∈ Cat.ports ws l, Cat.GoodPort ws p := by
  intro p hp
  simp only [ports, List.mem_flatMap] at hp
  obtain ⟨it, hit, hp⟩ := hp
  cases it with
  | node i b =>
      simp only [itemPorts, List.mem_singleton] at hp
      subst hp
      exact good_flatAddr i (h _ hit) b
  | wire a =>
      simp only [itemPorts, List.mem_map] at hp
      obtain ⟨l', hl', rfl⟩ := hp
      exact good_leaf (Cat.wl_listed a l' hl') (hW.out a l' hl')

include hW in
theorem good_ports_split {l : List Item} (hl : ∀ it ∈ l, it.InProgram ws) {n : ℕ} {c : List Item × List Item}
    (hc : splitItems ws n l = some c) :
    (∀ p ∈ Cat.ports ws c.1, Cat.GoodPort ws p) ∧ ∀ p ∈ Cat.ports ws c.2, Cat.GoodPort ws p := by
  have he := splitItems_append n l c.1 c.2 hc
  refine ⟨good_ports _ fun it hit => hl it ?_, good_ports _ fun it hit => hl it ?_⟩ <;> rw [← he] <;> simp [hit]

theorem goodPort_word {q : ℕ} {b : Bool} (h : Cat.GoodPort ws (q, b)) :
    ∀ a ∈ (Cat.plusProgram ws).word q, Cat.isColour a = false := by
  intro a ha
  cases b
  · exact h a ha
  · have hm : ∃ c ∈ WordNode.dualWord ((Cat.plusProgram ws).word q), c.1 = a.1 := by
      unfold WordNode.dualWord
      exact ⟨_, List.mem_map.mpr ⟨a, List.mem_reverse.mpr ha, rfl⟩, rfl⟩
    obtain ⟨c, hc, e⟩ := hm
    have := h c hc
    simp only [PlusCatalogue.isColour] at this ⊢
    rw [← e]; exact this

theorem good_dualPorts {ps : List (ℕ × Bool)} (h : ∀ p ∈ ps, Cat.GoodPort ws p) :
    ∀ p ∈ dualPorts ps, Cat.GoodPort ws p := by
  intro p hp
  simp only [dualPorts, List.mem_map, List.mem_reverse] at hp
  obtain ⟨p', hp', rfl⟩ := hp
  exact goodPort_of_word (goodPort_word (h p' hp')) _

theorem bg_identity {p : ℕ × Bool} {α : Prop} (_ : α) : Cat.BG ws (.identity p) := trivial
theorem bg_cup {p : ℕ × Bool} (h : Cat.GoodPort ws p) : Cat.BG ws (.cup p) := h
theorem bg_cap {p : ℕ × Bool} (h : Cat.GoodPort ws p) : Cat.BG ws (.cap p) := h
theorem bg_occ (k : Fin P.R.signature.coupons) : Cat.BG ws (.occ k) := trivial
theorem bg_read (a : Fin P.R.letters) : Cat.BG ws (.read a) := trivial

theorem bg_idPorts {α : Prop} : ∀ ps : List (ℕ × Bool), α → Cat.BG ws (Cat.idPorts ws ps)
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: q :: qs, h => ⟨trivial, bg_idPorts (q :: qs) h⟩

theorem bg_cupPorts : ∀ ps : List (ℕ × Bool), (∀ p ∈ ps, Cat.GoodPort ws p) → Cat.BG ws (Cat.cupPorts ws ps)
  | [], _ => trivial
  | [p], h => bg_cup (h p (List.mem_singleton_self _))
  | p :: q :: qs, h => ⟨bg_cup (h p (List.mem_cons_self ..)), trivial,
      bg_cupPorts (q :: qs) (fun p' hp' => h p' (List.mem_cons_of_mem _ hp')), trivial⟩

theorem bg_capPorts : ∀ ps : List (ℕ × Bool), (∀ p ∈ ps, Cat.GoodPort ws p) → Cat.BG ws (Cat.capPorts ws ps)
  | [], _ => trivial
  | [p], h => bg_cap (h p (List.mem_singleton_self _))
  | p :: q :: qs, h =>
      have hq : ∀ p' ∈ q :: qs, Cat.GoodPort ws p' := fun p' hp' => h p' (List.mem_cons_of_mem _ hp')
      ⟨⟨bg_idPorts _ trivial, bg_cap (h p (List.mem_cons_self ..)), bg_idPorts _ trivial⟩, bg_capPorts (q :: qs) hq⟩

theorem bg_crossP (s c : Bool) (p : ℕ × Bool) : Cat.BG ws (Cat.crossProgram ws s c p) := trivial

theorem bg_crossPinv (s c : Bool) {p : ℕ × Bool} (h : Cat.GoodPort ws p) : Cat.BG ws (Cat.crossPinv ws s c p) :=
  ⟨⟨bg_cup h, trivial, trivial⟩, ⟨trivial, bg_crossP s c _, trivial⟩, trivial, trivial, bg_cap h⟩

theorem bg_crossLeftRev (s c : Bool) {α : Prop} : ∀ qs : List (ℕ × Bool), α → Cat.BG ws (Cat.crossLeftRev ws s c qs)
  | [], _ => trivial
  | _ :: rest, h => ⟨⟨bg_idPorts _ trivial, bg_crossP s c _⟩, bg_crossLeftRev s c rest h, trivial⟩

theorem bg_crossLeft (s c : Bool) {α : Prop} (ps : List (ℕ × Bool)) (h : α) : Cat.BG ws (Cat.crossLeft ws s c ps) :=
  bg_crossLeftRev s c _ h

theorem bg_crossRight (s c : Bool) :
    ∀ ps : List (ℕ × Bool), (∀ q ∈ ps, Cat.GoodPort ws q) → Cat.BG ws (Cat.crossRight ws s c ps)
  | [], _ => trivial
  | p :: ps, h =>
      have hr : ∀ q' ∈ ps, Cat.GoodPort ws q' := fun q' hq' => h q' (List.mem_cons_of_mem _ hq')
      ⟨⟨bg_crossPinv s c (h p (List.mem_cons_self ..)), bg_idPorts _ trivial⟩, trivial, bg_crossRight s c ps hr⟩

theorem bg_readsAt (lg : ℕ → Letter → CExpr P.R.signature) (hlg : ∀ o a, Cat.BG ws (lg o a)) :
    ∀ (offset : ℕ) (w : Word), Cat.BG ws (Cat.readsAt ws lg offset w)
  | _, [] => trivial
  | offset, a :: rest => ⟨hlg offset a, bg_readsAt lg hlg (offset + 1) rest⟩

theorem bg_stdLegS (sel starts : ℕ → ℕ → ℕ → Bool) (i j o : ℕ) (a : Letter) :
    Cat.BG ws (Cat.stdLegS ws sel starts i j o a) := by
  unfold stdLegS
  split
  · trivial
  · unfold stdLeg
    split <;> trivial

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (hleg : ∀ i j o a, Cat.BG ws (leg i j o a))
include hleg

theorem bg_occSelAt (i j : ℕ) (k : Option (Fin P.R.signature.coupons)) (u v : Word) :
    ∀ c, Cat.occSelAt ws leg i j k u v = some c → Cat.BG ws c := by
  intro c h
  cases k with
  | none => cases h
  | some k =>
      cases h
      exact ⟨bg_readsAt _ (hleg i j) _ _, bg_occ _, bg_readsAt _ (hleg i j) _ _⟩

theorem bg_occAt (i j : ℕ) (k : Option (Fin P.R.signature.coupons)) (u v : Word) :
    ∀ c, Cat.occAt ws leg i j k u v = some c → Cat.BG ws c := by
  intro c h
  cases k with
  | none => cases h
  | some k =>
      cases h
      exact ⟨bg_readsAt _ (hleg i j) _ _, bg_occ _, bg_readsAt _ (hleg i j) _ _⟩

theorem bg_readoutMap (i : ℕ) (s : Bool) (k : ℕ) :
    ∀ (d p j : ℕ), Cat.ReadoutCovered ws s k d p → ∀ c, Cat.readoutMap ws leg i s k d p j = some c → Cat.BG ws c
  | 0, _, j, _, c, h => bg_occSelAt leg hleg i j _ _ _ c h
  | d + 1, p, j, hc, c, h => by
      obtain ⟨x, z, hxz, hx, _, hz⟩ := hc
      simp only [readoutMap, hxz, Option.bind_some, Option.map_eq_some_iff] at h
      obtain ⟨inner, hin, rfl⟩ := h
      have lx := good_flatAddr (Cat := Cat) x hx false
      have lxd := good_flatAddr (Cat := Cat) x hx true
      exact ⟨⟨bg_identity trivial, bg_cup lxd⟩,
        ⟨bg_crossRight s false _ (by simp only [List.mem_singleton]; rintro q rfl; exact lxd), bg_identity trivial⟩,
        bg_identity trivial, bg_readoutMap i s k d z j hz inner hin, bg_identity trivial⟩

mutual
theorem bg_treeMap (i : ℕ) (s : Bool) :
    ∀ (t : RTree) (j : ℕ), Cat.TreeCovered ws s t →
      ∀ c : CExpr P.R.signature × ℕ, Cat.treeMap ws leg i s t j = some c → Cat.BG ws c.1
  | .equality cs, j, hc, c, h => by
      simp only [treeMap] at h
      exact bg_forestMap i s cs j (by simpa [TreeCovered] using hc) c h
  | .crossing _ p inv ch, j, hc, c, h => by
      simp only [TreeCovered] at hc
      obtain ⟨hp, hch⟩ := hc
      simp only [treeMap, Option.map_eq_some_iff] at h
      obtain ⟨cj, hcj, rfl⟩ := h
      have hg := bg_treeMap i s ch j hch cj hcj
      have ly := good_flatAddr (Cat := Cat) p hp false
      have lyd := good_flatAddr (Cat := Cat) p hp true
      cases inv
      · exact ⟨⟨bg_identity trivial, bg_cup lyd⟩,
          ⟨bg_crossRight s false _ (by simp only [List.mem_singleton]; rintro q rfl; exact lyd), bg_identity trivial⟩,
          bg_identity trivial, hg, bg_identity trivial⟩
      · exact ⟨⟨bg_identity trivial, bg_cup ly⟩,
          ⟨bg_crossRight s false _ (by simp only [List.mem_singleton]; rintro q rfl; exact ly), bg_identity trivial⟩,
          bg_identity trivial, hg, bg_identity trivial⟩
  | .readout _ k p d, j, hc, c, h => by
      simp only [treeMap, Option.map_eq_some_iff] at h
      obtain ⟨e, he, rfl⟩ := h
      simp only [TreeCovered] at hc
      exact bg_readoutMap leg hleg i s k d p j hc.2 e he
  | .corner _, j, hc, c, h => by simp [TreeCovered] at hc

theorem bg_forestMap (i : ℕ) (s : Bool) :
    ∀ (f : RForest) (j : ℕ), Cat.ForestCovered ws s f →
      ∀ c : CExpr P.R.signature × ℕ, Cat.forestMap ws leg i s f j = some c → Cat.BG ws c.1
  | .nil, j, hc, c, h => by simp [ForestCovered] at hc
  | .cons t .nil, j, hc, c, h => by
      simp only [forestMap] at h
      exact bg_treeMap i s t j (by simpa [ForestCovered] using hc) c h
  | .cons t (.cons t' rest), j, hc, c, h => by
      simp only [ForestCovered] at hc
      obtain ⟨_, ht, hr⟩ := hc
      simp only [forestMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨dup, hdup, tj, htj, rj, hrj, rfl⟩ := h
      exact ⟨bg_occAt leg hleg i j _ _ _ dup hdup, bg_forestMap i s (.cons t' rest) tj.2 hr rj hrj,
        bg_treeMap i s t (j + 1) ht tj htj⟩
end

omit hleg in
theorem bg_transB {a : ℕ × Bool} (ha : Cat.GoodPort ws a) {M : ℕ} (hM : (M, false) ∈ Cat.letters)
    (hN : (Cat.trW (portWordAt (Cat.plusProgram ws) a) M, false) ∈ Cat.letters) : Cat.BG ws (Cat.transB ws a M) :=
  ⟨trivial, trivial, trivial⟩

omit hleg in
theorem bg_transF (hcl : Cat.BankClosed) :
    ∀ (D : List (ℕ × Bool)) (M : ℕ), (∀ q ∈ D, Cat.GoodPort ws q) → Cat.bank M → Cat.BG ws (Cat.transF ws D M)
  | [], M, _, hM => bg_identity trivial
  | [a], M, hD, hM => bg_transB (hD a List.mem_cons_self) (hcl [] M hM).2
      ((hcl [] _ (hcl _ M hM).1).2)
  | a :: b :: L, M, hD, hM =>
      ⟨⟨bg_identity trivial,
          bg_transF hcl (b :: L) M (fun q hq => hD q (List.mem_cons_of_mem _ hq)) hM⟩,
        ⟨bg_transB (hD a List.mem_cons_self) (hcl [] _ (Cat.bank_trF (ws := ws) hcl (b :: L) M hM)).2
            (hcl [] _ (hcl _ _ (Cat.bank_trF (ws := ws) hcl (b :: L) M hM)).1).2,
          bg_idPorts _ (fun q hq => hD q (List.mem_cons_of_mem _ hq))⟩⟩

omit hleg in
theorem bg_sideE (hcl : Cat.BankClosed) {D : List (ℕ × Bool)} (hD : ∀ q ∈ D, Cat.GoodPort ws q) {ok : Bool} {wires : List Item}
    {tgtWires : List Item} {x : CExpr P.R.signature} (hx : Cat.BG ws x) : Cat.BG ws (Cat.sideE ws D ok wires tgtWires x) := by
  unfold sideE
  split_ifs with hok
  swap
  · exact hx
  unfold sideCore
  split
  · exact bg_idPorts _ hD
  · rename_i a b
    have hW : ∀ y, Cat.wl a = [y] → y ∈ Cat.letters := fun y hy =>
      Cat.wl_listed a _ (by rw [hy]; exact List.mem_singleton_self _)
    split
    · rename_i N hN
      split_ifs with hc
      · obtain ⟨-, hbM, hrt, -⟩ := hc
        have hNt := hW _ hN
        have hMf := (hcl [] _ hbM).2
        have hMt : (Cat.trW (WordNode.dualWord (Cat.portsWord ws D)) N, true) ∈ Cat.letters :=
          by simpa using Cat.letters_dual _ hMf
        have hNf : (N, false) ∈ Cat.letters := by simpa using Cat.letters_dual _ hNt
        exact ⟨⟨bg_identity trivial, bg_idPorts _ hD, bg_cup (good_leaf hMf (Fact.out (p := ∀ M, Cat.bank M → Cat.isColour (M, false) = false) _ hbM))⟩,
          ⟨bg_identity trivial, bg_transF hcl D _ hD hbM, bg_identity trivial⟩,
          bg_cap (good_leaf hNf (by rw [isColour_flip_f]; exact Fact.out (p := ∀ x, ∀ a ∈ Cat.wl x, Cat.isColour a = false) a _ (by rw [hN]; exact List.mem_singleton_self _))), bg_idPorts _ hD, bg_identity trivial⟩
      · exact hx
    · rename_i M hM
      split_ifs with hb'
      · have hb := hb'.1
        have hMl := hW _ hM
        have hNl := (hcl [] _ (Cat.bank_trF (ws := ws) hcl (dualPorts D) M hb)).2
        exact ⟨⟨bg_cupPorts _ hD, bg_identity trivial, bg_idPorts _ hD⟩,
          ⟨bg_idPorts _ hD, bg_transF hcl (dualPorts D) M (good_dualPorts hD) hb, bg_idPorts _ hD⟩,
          bg_idPorts _ hD, bg_identity trivial, bg_capPorts _ hD⟩
      · exact hx
    · exact hx
  · exact hx

variable (K : RecordKit)

theorem bg_nodePlus (legs : ℕ → Option (List Item × List Item)) (env : ℕ → Option (CExpr P.R.signature))
    (henv : ∀ j c, env j = some c → Cat.BG ws c)
    (hlegs : ∀ j la, legs j = some la → ∀ it ∈ la.1 ++ la.2, it.InProgram ws) (i : ℕ) :
    ∀ (e : ENode), Cat.NodeCovered ws K e → ∀ c, Cat.nodePlus ws leg K legs env i e = some c → Cat.BG ws c := by
  intro e hcov c h
  have hl1 : ∀ {j la}, legs j = some la → ∀ it ∈ la.1, it.InProgram ws :=
    fun hj it hit => hlegs _ _ hj it (List.mem_append_left _ hit)
  have hl2 : ∀ {j la}, legs j = some la → ∀ it ∈ la.2, it.InProgram ws :=
    fun hj it hit => hlegs _ _ hj it (List.mem_append_right _ hit)
  cases e with
  | fixed t s g => exact bg_occSelAt leg hleg i 0 _ _ _ c h
  | fixedMap t s g => exact bg_occSelAt leg hleg i 0 _ _ _ c h
  | cup p =>
      simp only [nodePlus, Option.some.injEq] at h
      subst h; exact bg_cup (good_flatAddr p hcov false)
  | ident p =>
      simp only [nodePlus, Option.some.injEq] at h
      subst h; exact bg_identity trivial
  | rotMap tR tL j k =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨xR, hxR, xL, hxL, xJ, hxJ, lR, hlR, lL, hlL, lJ, hlJ, cJ, hcJ, cR, hcR, cL, hc_l, cLt, hcLt, cRt, hcRt, rfl⟩ := h
      obtain ⟨hJ1, hJ2⟩ := good_ports_split (Cat := Cat) (hl2 hlJ) hcJ
      obtain ⟨hR1, _⟩ := good_ports_split (Cat := Cat) (hl1 hlR) hcR
      obtain ⟨hL1, _⟩ := good_ports_split (Cat := Cat) (hl1 hlL) hc_l
      obtain ⟨_, hLt2⟩ := good_ports_split (Cat := Cat) (hl2 hlL) hcLt
      have hU : ∀ q ∈ Cat.ports ws (cR.1 ++ cL.1), Cat.GoodPort ws q := by
        intro q hq
        simp only [ports, List.flatMap_append, List.mem_append] at hq
        rcases hq with hq | hq
        · exact hR1 q hq
        · exact hL1 q hq
      exact ⟨⟨bg_idPorts _ hU, bg_cupPorts _ (good_dualPorts hJ1)⟩,
        ⟨⟨⟨bg_idPorts _ hR1, bg_sideE hcov.1 (good_dualPorts hJ1) (henv _ _ hxL)⟩,
          bg_sideE hcov.1 (good_dualPorts hJ1) (henv _ _ hxR), bg_idPorts _ hLt2⟩, bg_idPorts _ hJ1⟩,
        ⟨bg_idPorts _ (good_dualPorts hJ1), henv _ _ hxJ, bg_idPorts _ hJ1⟩, bg_capPorts _ hJ1,
        bg_idPorts _ (fun q hq => (List.mem_append.mp hq).elim (hJ2 q) (hJ1 q))⟩
  | juxt a b =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact ⟨henv _ _ hx, henv _ _ hy⟩
  | mtensor a b =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact ⟨henv _ _ hx, henv _ _ hy⟩
  | apply m a =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact ⟨henv _ _ hx, henv _ _ hy⟩
  | mcomp a b =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact ⟨henv _ _ hx, henv _ _ hy⟩
  | scalar _ a =>
      simp only [nodePlus] at h
      exact henv _ _ h
  | placeCup p a n =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, hla, cc, hcc, rfl⟩ := h
      obtain ⟨h1, h2⟩ := good_ports_split (Cat := Cat) (hl2 hla) hcc
      exact ⟨henv _ _ hx, bg_idPorts _ h1, bg_cup (good_flatAddr p hcov false), bg_idPorts _ h2⟩
  | rotate a n =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, hla, cc, hcc, rfl⟩ := h
      obtain ⟨h1, h2⟩ := good_ports_split (Cat := Cat) (hl2 hla) hcc
      exact ⟨bg_cupPorts _ (good_dualPorts h1), ⟨bg_idPorts _ (good_dualPorts h1), henv _ _ hx, bg_idPorts _ h1⟩,
        bg_capPorts _ h1, bg_idPorts _ (fun q hq => (List.mem_append.mp hq).elim (h2 q) (h1 q))⟩
  | close a n p =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, hla, cc, hcc, dd, hdd, rfl⟩ := h
      obtain ⟨h1, h2⟩ := good_ports_split (Cat := Cat) (hl2 hla) hcc
      have hcc2 : ∀ it ∈ cc.2, it.InProgram ws := by
        intro it hit
        refine hl2 hla it ?_
        rw [← splitItems_append n la.2 cc.1 cc.2 hcc]; simp [hit]
      obtain ⟨_, h3⟩ := good_ports_split (Cat := Cat) hcc2 hdd
      exact ⟨henv _ _ hx, bg_idPorts _ h1, bg_cap (good_flatAddr p hcov true), bg_idPorts _ h3⟩
  | bend a n =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, hla, cc, hcc, rfl⟩ := h
      obtain ⟨h1, h2⟩ := good_ports_split (Cat := Cat) (hl1 hla) hcc
      exact ⟨⟨bg_cupPorts _ (good_dualPorts h1), bg_idPorts _ h2⟩, bg_idPorts _ (good_dualPorts h1), henv _ _ hx⟩
  | transport p w inv =>
      have hp : p < ws.length := hcov.1
      have hX : ∀ q ∈ Cat.ports ws [Item.node p false], Cat.GoodPort ws q :=
        good_ports _ (by simp only [List.mem_singleton]; rintro it rfl; exact hp)
      simp only [nodePlus] at h
      have hfp := good_flatAddr (Cat := Cat) p hp false
      have hW : ∀ x, Cat.wl (K.wire w) = [x] → x ∈ Cat.letters := fun x hx =>
        Cat.wl_listed (K.wire w) _ (by rw [hx]; simp)
      split at h
      · rename_i M hmatch
        have hM := hW _ hmatch
        split_ifs at h with hbk hinv
        · cases h
          obtain ⟨nn, hnn⟩ : ∃ nn, Cat.wl nn = [(Cat.trW (WordNode.dualWord (Cat.flatW (ws.word p))) M, false)] := by
            rcases hcov.2 with ⟨M', nn, hm', -, -, hnn⟩ | ⟨N, nn, -, -, hN, -⟩
            · rw [hm'] at hmatch
              simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hmatch
              subst hmatch
              exact ⟨nn, by rw [hnn]; simp [hinv]⟩
            · rw [hN] at hmatch; simp at hmatch
          have hNl := Cat.wl_listed nn _ (by rw [hnn]; exact List.mem_singleton_self _)
          exact ⟨⟨bg_cup (good_flatAddr p hp false), bg_identity trivial, bg_identity trivial⟩,
            ⟨bg_identity trivial, ⟨trivial, trivial, trivial⟩,
              bg_identity trivial⟩, bg_identity trivial, bg_identity trivial, bg_cap hfp⟩
        · cases h
          obtain ⟨nn, hnn⟩ : ∃ nn, Cat.wl nn = [(Cat.trW (Cat.flatW (ws.word p)) M, false)] := by
            rcases hcov.2 with ⟨M', nn, hm', -, -, hnn⟩ | ⟨N, nn, -, -, hN, -⟩
            · rw [hm'] at hmatch
              simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hmatch
              subst hmatch
              exact ⟨nn, by rw [hnn]; simp [hinv]⟩
            · rw [hN] at hmatch; simp at hmatch
          have hNl := Cat.wl_listed nn _ (by rw [hnn]; exact List.mem_singleton_self _)
          exact ⟨trivial, trivial, trivial⟩
      · rename_i N hmatch
        have hN := hW _ hmatch
        split_ifs at h with hc
        · cases h
          obtain ⟨nn, hnn⟩ : ∃ nn, Cat.wl nn = [(Cat.trW (WordNode.dualWord (Cat.flatW (ws.word p))) N, true)] := by
            rcases hcov.2 with ⟨M', nn, hm', -⟩ | ⟨N', nn, -, -, hN', -, -, -, -, hnn⟩
            · rw [hm'] at hmatch; simp at hmatch
            · rw [hN'] at hmatch
              simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hmatch
              subst hmatch
              exact ⟨nn, hnn⟩
          have hMt := Cat.wl_listed nn _ (by rw [hnn]; exact List.mem_singleton_self _)
          have hMf := Cat.letters_dual _ hMt
          have hNf := Cat.letters_dual _ hN
          simp only [Bool.not_true] at hMf hNf
          exact ⟨⟨bg_identity trivial, bg_identity trivial, bg_cup (good_leaf hMf (by rw [isColour_flip_f]; exact Fact.out (p := ∀ x, ∀ a ∈ Cat.wl x, Cat.isColour a = false) nn _ (by rw [hnn]; exact List.mem_singleton_self _)))⟩,
            ⟨bg_identity trivial, ⟨trivial, trivial, trivial⟩,
              bg_identity trivial⟩, bg_cap (good_leaf hNf (by rw [isColour_flip_f]; exact Fact.out (p := ∀ x, ∀ a ∈ Cat.wl x, Cat.isColour a = false) (K.wire w) _ (by rw [hmatch]; exact List.mem_singleton_self _))), bg_identity trivial, bg_identity trivial⟩
      · cases h
  | detached t w =>
      obtain ⟨m, hm, _, _, _, htc⟩ := hcov
      simp only [nodePlus] at h
      split at h
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨incl, hincl, one, hone, tm, htm, two, htwo, l, hl, rfl⟩ := h
        rename_i m' hm'
        have hmm : m' = m := by rw [hm] at hm'; exact (List.singleton_inj.mp hm').symm
        subst hmm
        have hY := good_ports (Cat := Cat) (dualItems l) (by
          intro it hit
          simp only [dualItems, List.mem_map, List.mem_reverse] at hit
          obtain ⟨it', h1, rfl⟩ := hit
          have := items_inProgram _ t htc l hl it' h1
          cases it' <;> simpa [Item.dual, Item.InProgram] using this)
        exact ⟨bg_occAt leg hleg i 0 _ _ _ incl hincl,
          ⟨bg_identity trivial, ⟨bg_occAt leg hleg i 1 _ _ _ one hone,
            bg_treeMap leg hleg i _ t 2 htc tm htm⟩, bg_identity trivial⟩,
          ⟨bg_identity trivial, bg_crossLeft _ _ _ hY⟩, bg_occAt leg hleg i _ _ _ _ two htwo,
          bg_idPorts _ hY⟩
      · cases h

theorem bg_plusFrom (legs : ℕ → Option (List Item × List Item))
    (hlegs : ∀ j la, legs j = some la → ∀ it ∈ la.1 ++ la.2, it.InProgram ws) :
    ∀ (i : ℕ) (acc : List (Option (CExpr P.R.signature))) (es : List ENode),
      (∀ e ∈ es, Cat.NodeCovered ws K e) → (∀ c ∈ acc, ∀ x, c = some x → Cat.BG ws x) →
        ∀ c ∈ Cat.plusFrom ws leg K legs i acc es, ∀ x, c = some x → Cat.BG ws x
  | _, acc, [], _, hacc => hacc
  | i, acc, e :: rest, hes, hacc => by
      simp only [plusFrom]
      refine bg_plusFrom legs hlegs (i + 1) _ rest (fun e' he' => hes e' (List.mem_cons_of_mem _ he')) ?_
      intro c hc x hx
      rcases List.mem_append.mp hc with hc | hc
      · exact hacc c hc x hx
      · rw [List.mem_singleton] at hc
        subst hc
        refine bg_nodePlus leg hleg K legs _ ?_ hlegs i e (hes e (List.mem_cons_self ..)) x hx
        intro j c' hc'
        rcases Nat.lt_or_ge j acc.length with hj | hj
        · rw [List.getD_eq_getElem _ _ hj] at hc'
          exact hacc _ (List.getElem_mem hj) c' hc'
        · rw [List.getD_eq_default _ _ hj] at hc'; cases hc'


end BendsG

end PlusCatalogue

/-- **No cup and no cap of the expansion bends a colour letter**, for legs that bend none, when no letter of a word
spelling a letter of the catalogue is a colour letter and no current of a bank is one. -/
theorem Record.plusWithG_bendsGood (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
    (hwl : ∀ x, ∀ a ∈ Cat.wl x, Cat.isColour a = false) (hbank : ∀ M, Cat.bank M → Cat.isColour (M, false) = false)
    (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (hleg : ∀ i j o a, Cat.BG r.program (leg i j o a))
    (hwt : r.WellTyped K) (hcov : r.Covered Cat K) :
    Cat.BG r.program (Record.plusWithG Cat leg K r).2 := by
  haveI : Fact (∀ x, ∀ a ∈ Cat.wl x, Cat.isColour a = false) := ⟨hwl⟩
  haveI : Fact (∀ M, Cat.bank M → Cat.isColour (M, false) = false) := ⟨hbank⟩
  simp only [Record.plusWithG]
  cases hx : (PlusCatalogue.plusFrom Cat r.program leg K (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none with
  | none => exact trivial
  | some x =>
      simp only [Option.getD_some]
      have hall := PlusCatalogue.BendsG.bg_plusFrom leg hleg K (r.exprLegs K) (Record.exprLegs_inProgram K r hwt) 0 []
        r.exprs hcov (fun c hc => absurd hc List.not_mem_nil)
      rcases Nat.lt_or_ge r.rootNode (PlusCatalogue.plusFrom Cat r.program leg K (r.exprLegs K) 0 [] r.exprs).length
        with hj | hj
      · rw [List.getD_eq_getElem _ _ hj] at hx
        exact hall _ (List.getElem_mem hj) x hx
      · rw [List.getD_eq_default _ _ hj] at hx; cases hx

/-- **No cup and no cap of the expansion with readers at the starts of the runs bends a colour letter.** -/
theorem Record.plusWith_bendsGood (Cat : PlusCatalogue P) (starts : ℕ → ℕ → ℕ → Bool) (K : RecordKit) (r : Record)
    (hwl : ∀ x, ∀ a ∈ Cat.wl x, Cat.isColour a = false) (hbank : ∀ M, Cat.bank M → Cat.isColour (M, false) = false)
    (hwt : r.WellTyped K) (hcov : r.Covered Cat K) :
    Cat.BG r.program (Record.plusWith Cat starts K r).2 :=
  haveI : Fact (∀ x, ∀ a ∈ Cat.wl x, Cat.isColour a = false) := ⟨hwl⟩
  haveI : Fact (∀ M, Cat.bank M → Cat.isColour (M, false) = false) := ⟨hbank⟩
  Record.plusWithG_bendsGood Cat K r hwl hbank _ (fun i j o a => PlusCatalogue.BendsG.bg_stdLegS _ starts i j o a) hwt hcov

end SymPlGH.Paper.Section14Record
