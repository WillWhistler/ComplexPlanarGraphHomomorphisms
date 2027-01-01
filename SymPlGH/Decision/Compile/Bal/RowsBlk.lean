module

public import SymPlGH.Decision.Compile.Bal.RowsRd
public import SymPlGH.Decision.Compile.Bal.SymPass

/-!
# Token readings of the encoding blocks

Lemma 43.2 (the transitions): the encoding `E_X` of a general word reads its letters from the unit by the
transitions `T_{iU,L} = (e_{i,L} 1_U)(1_i c_{U,L})`. The readings of the blocks of these transitions are
token expressions in the matrices of the shape: the passages of the symmetric letters (swaps and
`c_{D,l}`), the blocks of the decompositions `e_{il}`, the flat projections and the unitors (`cabT`,
`encT`, `startT`). At data read from the shape (`Dt.Matches`, `SlotsRead`) every block of `enc` is read by
its tokens (`encT_rd`), and every block of the encoding `E_X` from the unit by its tokens after the start
(`encodings_rd`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.RowsRd

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Diagram RowsTok RowsEnc

variable (s : Shape) (bas : List ℕ)

/-- **The tokens of the cabled passage** of a symmetric word through an object with code list `lX`,
from the tokens of the passages of its letters. -/
def cabT (lX : List ℕ) (Ct : s.Sym → List MTok) : Word s.Sym → List MTok
  | .empty => tComp (tLu s bas lX) (tAdj (tRu s bas lX))
  | .letter a => Ct a
  | .tensor U V =>
    tComp (tFP s (s.sl U ++ (s.sl V ++ lX)))
      (tComp (tWl s (s.sl U) (lX ++ s.sl V) (cabT lX Ct V))
        (tComp (tAdj (tFP s (s.sl U ++ (lX ++ s.sl V))))
          (tComp (tWr s (lX ++ s.sl U) (s.sl V) (cabT lX Ct U)) (tFP s (lX ++ (s.sl U ++ s.sl V))))))

/-- The tokens of the passage `c_{U,L}` of a symmetric word through a general letter. -/
def plT (U : Word s.Sym) (L : s.Sym ⊕ s.Rem) : List MTok :=
  cabT s bas [s.gc L] (fun b => [(0, s.lidx b L, 0)]) U

/-- The code list of the normal word `R_i U`. -/
def nl (i : Option s.Rem) (U : Word s.Sym) : List ℕ := s.rl i ++ s.sl U

/-- **The tokens of the blocks of the transitions** `E_{iU;Y}`. -/
def encT : Word (s.Sym ⊕ s.Rem) → Option s.Rem → Word s.Sym → List (Option s.Rem × Word s.Sym × List MTok)
  | .empty, i, U => [(i, U, tRu s bas (nl s i U))]
  | .letter (.inl a), i, U =>
    [(i, .tensor (.letter a) U, tComp (tFP s (s.rl i ++ (s.sl U ++ [s.gc (.inl a)])))
      (tWl s (s.rl i) ([s.gc (.inl a)] ++ s.sl U) (plT s bas U (.inl a))))]
  | .letter (.inr l), i, U => (s.eblk (s.ocode i) l.val).map fun e =>
    (s.odec e.1, .tensor (s.canonS e.2.1) U,
      tComp (tFP s (s.rl i ++ (s.sl U ++ [s.gc (.inr l)])))
        (tComp (tWl s (s.rl i) ([s.gc (.inr l)] ++ s.sl U) (plT s bas U (.inr l)))
          (tComp (tAdj (tFP s (s.rl i ++ ([s.gc (.inr l)] ++ s.sl U))))
            (tComp (tWr s (nl s (s.odec e.1) (s.canonS e.2.1)) (s.sl U) [(0, e.2.2, 0)])
              (tFP s (s.rl (s.odec e.1) ++ (s.sl (s.canonS e.2.1) ++ s.sl U)))))))
  | .tensor Y₁ Y₂, i, U => (encT Y₁ i U).flatMap fun p => (encT Y₂ p.1 p.2.1).map fun q =>
    (q.1, q.2.1, tComp (tAdj (tFP s (nl s i U ++ (s.gl' Y₁ ++ s.gl' Y₂))))
      (tComp (tWr s (nl s p.1 p.2.1) (s.gl' Y₂) p.2.2) q.2.2))


/-- The tokens of the encoding `E_X` from the unit. -/
def encsT (s : Shape) (bas : List ℕ) (X : Word (s.Sym ⊕ s.Rem)) : List (Option s.Rem × Word s.Sym × List MTok) :=
  (encT s bas X none .empty).map fun q => (q.1, q.2.1, tComp (startT s bas (s.gl' X)) q.2.2)

/-! ### The blocks on data decode to the blocks on words -/

/-- A block on data decoded: remainder index, symmetric word and tokens. -/
def decBlk (b : BlkD) : Option s.Rem × Word s.Sym × List MTok := (s.odec b.1, s.canonS b.2.1, b.2.2)

/-- The token cabling of a decoded word is a word fold. -/
theorem cab_wdec (lX : List ℕ) (h : ℕ → List MTok) : ∀ W : Word ℕ,
    (s.sl (wdec s.decS W), cabT s bas lX (fun b => h b.val) (wdec s.decS W)) =
      Prog.wcata (blkCab0 s bas lX) (blkCabLeaf s bas lX h) (blkCabNd s lX) W
  | .empty => rfl
  | .letter c => by
    show (wcode s.scode ((s.decS c).elim .empty .letter),
      cabT s bas lX (fun b => h b.val) ((s.decS c).elim .empty .letter)) = blkCabLeaf s bas lX h c
    unfold blkCabLeaf Shape.decS
    by_cases hc : c < s.nsym
    · rw [dite_of hc, ite_of hc]; rfl
    · rw [dite_of_not hc, ite_of_not hc]; rfl
  | .tensor U V => by
    rw [Prog.wcata, ← cab_wdec lX h U, ← cab_wdec lX h V]
    rfl

/-- The placement token of a canonical symmetric word is its block placement. -/
theorem plT_canonS (u : List ℕ) (L : s.Sym ⊕ s.Rem) : plT s bas (s.canonS u) L = blkPl s bas u (s.gidx L) := by
  have e1 : (fun b : s.Sym => [((0 : ℕ), s.lidx b L, (0 : ℕ))]) =
      fun b => (fun c => [((0 : ℕ), Prog.lidxN s (s.gidx L) c, (0 : ℕ))]) b.val :=
    funext fun b => by rw [Prog.lidx_eq]
  have e2 : plT s bas (s.canonS u) L = cabT s bas [s.gidx L + 1]
      (fun b => (fun c => [((0 : ℕ), Prog.lidxN s (s.gidx L) c, (0 : ℕ))]) b.val) (wdec s.decS (decW u)) := by
    rw [plT, Prog.gc_eq, e1]; rfl
  rw [e2]
  exact congrArg Prod.snd (cab_wdec s bas [s.gidx L + 1] (fun c => [(0, Prog.lidxN s (s.gidx L) c, 0)]) (decW u))

/-- Decoding the token leaf blocks gives the encoding blocks of the leaf. -/
theorem blkLeaf_dec (c k : ℕ) (u : List ℕ) :
    (blkLeaf s bas c k u).map (decBlk s) = encT s bas (leafO (s.decG0 c)) (s.odec k) (s.canonS u) := by
  unfold blkLeaf Shape.decG0
  by_cases h0 : c = 0
  · rw [ite_of h0, ite_of h0]
    simp only [List.map_cons, List.map_nil, decBlk, Prog.canonS_nrm]; rfl
  · obtain ⟨a, rfl⟩ : ∃ a, c = a + 1 := ⟨c - 1, by omega⟩
    rw [ite_of_not h0, ite_of_not h0, Nat.add_sub_cancel, Shape.decG]
    by_cases h1 : a < s.nsym
    · rw [ite_of h1, dite_of h1]
      simp only [List.map_cons, List.map_nil, decBlk, Prog.canonS_letter s a h1]
      rw [show blkPl s bas u a = plT s bas (s.canonS u) (.inl ⟨a, h1⟩) from (plT_canonS s bas u (.inl ⟨a, h1⟩)).symm]
      rfl
    · rw [ite_of_not h1, dite_of_not h1]
      obtain ⟨l, rfl⟩ : ∃ l, a = s.nsym + l := ⟨a - s.nsym, by omega⟩
      rw [Nat.add_sub_cancel_left]
      by_cases h2 : l < s.nrem
      · rw [ite_of h2, dite_of h2, List.map_map]
        rw [show blkPl s bas u (s.nsym + l) = plT s bas (s.canonS u) (.inr ⟨l, h2⟩) from
          (plT_canonS s bas u (.inr ⟨l, h2⟩)).symm]
        refine List.map_congr_left fun x _ => ?_
        simp only [Function.comp, decBlk, Prog.canonS_cat]
        rfl
      · rw [ite_of_not h2, dite_of_not h2]
        simp only [List.map_cons, List.map_nil, decBlk, Prog.canonS_nrm]; rfl

/-- The code zero decodes to no remainder letter. -/
theorem odec_zero : s.odec 0 = none := by simp [Shape.odec]

/-- **The forward pass on data decodes to the transitions** `E_{iU;X}` of the right-nested word, with the
accumulated tokens of each partial block appended. -/
theorem blkPass_dec : ∀ (l : List ℕ) (ts : List BlkD),
    (blkPass s bas l ts).map (decBlk s) = ts.flatMap fun t =>
      (encT s bas (s.canonG l) (s.odec t.1) (s.canonS t.2.1)).map fun q => (q.1, q.2.1, q.2.2 ++ t.2.2)
  | [], ts => by
    rw [blkPass, List.map_map]
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      rw [List.map_cons, List.flatMap_cons, ← ih]
      simp only [Function.comp, decBlk, Prog.canonS_nrm]
      rfl
  | [c], ts => by
    rw [blkPass, List.map_flatMap]
    refine List.flatMap_congr fun t _ => ?_
    rw [blkFinal, List.map_map, show s.canonG [c] = leafO (s.decG0 c) from rfl, ← blkLeaf_dec, List.map_map]
    rfl
  | c :: d :: l, ts => by
    rw [blkPass, blkPass_dec (d :: l), List.flatMap_assoc]
    refine List.flatMap_congr fun t _ => ?_
    rw [blkStep, List.flatMap_map, show s.canonG (c :: d :: l) = .tensor (leafO (s.decG0 c)) (s.canonG (d :: l)) from rfl,
      encT, ← blkLeaf_dec, List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun p _ => ?_
    rw [List.map_map]
    refine List.map_congr_left fun q _ => ?_
    simp only [Function.comp, decBlk, tComp, tAdj, blkNl, Prog.gl_leaf_decG0, List.append_assoc]
    rfl

/-- **The encoding blocks on data decode to the encoding tokens** of the right-nested word. -/
theorem encBlocks_dec (cs : List ℕ) : (encBlocks s bas cs).map (decBlk s) = encsT s bas (s.canonG cs) := by
  rw [encBlocks, encsT, List.map_map]
  have h := blkPass_dec s bas cs [(0, [0], [])]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, odec_zero] at h
  have e : (decBlk s ∘ fun q : BlkD => (q.1, q.2.1, tComp (startT s bas (s.gl' (s.canonG cs))) q.2.2)) =
      (fun r : Option s.Rem × Word s.Sym × List MTok => (r.1, r.2.1, tComp (startT s bas (s.gl' (s.canonG cs))) r.2.2)) ∘
        decBlk s := rfl
  rw [e, ← List.map_map, h, List.map_map]
  rfl

/-! ### Readings of the blocks -/

section Model

variable {s : Shape} {A : ℕ → FM} (M : Model s A) {bas : List ℕ}

/-- The actions of the basis on every letter code have the sizes of the letters. -/
def ActAll (s : Shape) : Prop := ∀ c ≤ s.dims.length, ActSz s c

/-- When the symmetric letters are among the listed letters, every remainder code is within range. -/
theorem rcode_le (hns : s.nsym ≤ s.dims.length) (i : Option s.Rem) : s.rcode i ≤ s.dims.length := by
  rcases i with _ | l
  · exact Nat.zero_le _
  · have := l.isLt; simp only [Shape.rcode, Shape.nrem] at this ⊢; omega

/-- When the symmetric letters are among the listed letters, every letter code is within range. -/
theorem gc_le (hns : s.nsym ≤ s.dims.length) (L : s.Sym ⊕ s.Rem) : s.gc L ≤ s.dims.length := by
  rcases L with a | l
  · have := a.isLt; simp only [Shape.gc]; omega
  · have := l.isLt; simp only [Shape.gc, Shape.nrem] at this ⊢; omega

/-- When all actions are checked, the code list of every symmetric word passes the action check. -/
theorem actOK_sl (hA : ActAll s) (hns : s.nsym ≤ s.dims.length) : ∀ U : Word s.Sym, ActOK (s := s) (s.sl U)
  | .empty => fun c hc => by simp at hc; subst hc; exact ⟨hA 0 (Nat.zero_le _), Nat.zero_le _⟩
  | .letter a => fun c hc => by
    simp at hc; subst hc; have := a.isLt
    exact ⟨hA _ (by simp [Shape.scode]; omega), Shape.le_ncode (by simp [Shape.scode]; omega)⟩
  | .tensor U V => (actOK_sl hA hns U).append (actOK_sl hA hns V)

/-- When all actions are checked, the code list of every word passes the action check. -/
theorem actOK_gl (hA : ActAll s) (hns : s.nsym ≤ s.dims.length) :
    ∀ X : Word (s.Sym ⊕ s.Rem), ActOK (s := s) (s.gl' X)
  | .empty => fun c hc => by simp at hc; subst hc; exact ⟨hA 0 (Nat.zero_le _), Nat.zero_le _⟩
  | .letter L => fun c hc => by
    simp at hc; subst hc; exact ⟨hA _ (gc_le hns L), Shape.le_ncode (gc_le hns L)⟩
  | .tensor U V => (actOK_gl hA hns U).append (actOK_gl hA hns V)

/-- When all actions are checked, the code list of every remainder position passes the action
    check. -/
theorem actOK_rl (hA : ActAll s) (hns : s.nsym ≤ s.dims.length) (i : Option s.Rem) : ActOK (s := s) (s.rl i) :=
  fun c hc => by
    simp [Shape.rl] at hc; subst hc; exact ⟨hA _ (rcode_le hns i), Shape.le_ncode (rcode_le hns i)⟩

/-- **The cable tokens read the cabled passage.** -/
theorem cabT_rd (hk : 0 < s.kdim) (hb : BasisOK (s := s) (A := A) bas) (hA : ActAll s)
    (hns : s.nsym ≤ s.dims.length) {X : M.C} {lX : List ℕ} (hX : M.r.ol X = lX) (hXn : lX ≠ [])
    (hXa : ActOK (s := s) lX) (c : ∀ a : s.Sym, M.D a ⊗ X ⟶ X ⊗ M.D a) (Ct : s.Sym → List MTok)
    (hC : ∀ a, RdEv M (Ct a) (c a)) : ∀ U : Word s.Sym, RdEv M (cabT s bas lX Ct U) (LetterPassages.cable c U)
  | .empty => by
    subst hX
    have h1 := rd_lu (M := M) hk hb (hA 0 (Nat.zero_le _)) X hXn hXa
    have h2 := rd_ruI (M := M) hk hb (hA 0 (Nat.zero_le _)) X hXn hXa
    exact rd_comp h1 h2
  | .letter a => hC a
  | .tensor U V => by
    subst hX
    have hU := cabT_rd hk hb hA hns rfl hXn hXa c Ct hC U
    have hV := cabT_rd hk hb hA hns rfl hXn hXa c Ct hC V
    have oU := M.ol_real U
    have oV := M.ol_real V
    have aU := actOK_sl hA hns U
    have aV := actOK_sl hA hns V
    have nU := s.sl_ne U
    have nV := s.sl_ne V
    show RdEv M _ ((α_ _ _ _).hom ≫ real M.D U ◁ LetterPassages.cable c V ≫ (α_ _ _ _).inv ≫
      LetterPassages.cable c U ▷ real M.D V ≫
      (α_ _ _ _).hom)
    refine rd_comp ?_ (rd_comp ?_ (rd_comp ?_ (rd_comp ?_ ?_)))
    · have := rd_assoc (M := M) hk (real M.D U) (real M.D V) X (by rw [oU]; exact nU) (by rw [oU]; exact aU)
        (by rw [oV]; exact aV) hXa
      rwa [oU, oV] at this
    · have := rd_wl (M := M) hk (real M.D U) hV (by rw [oU]; exact nU) (by rw [oU]; exact aU)
        (by rw [M.r.ol_tensor, oV]; exact hXa.append aV)
      rwa [oU, M.r.ol_tensor, oV] at this
    · have := rd_assocInv (M := M) hk (real M.D U) X (real M.D V) (by rw [oU]; exact nU) (by rw [oU]; exact aU)
        hXa (by rw [oV]; exact aV)
      rwa [oU, oV] at this
    · have := rd_wr (M := M) hk (real M.D V) hU (by rw [M.r.ol_tensor]; simp [hXn])
        (by rw [oV]; exact nV) (by rw [M.r.ol_tensor, oU]; exact hXa.append aU) (by rw [oV]; exact aV)
      rwa [M.r.ol_tensor, oU, oV] at this
    · have := rd_assoc (M := M) hk X (real M.D U) (real M.D V) hXn hXa (by rw [oU]; exact aU)
        (by rw [oV]; exact aV)
      rwa [oU, oV] at this

variable {M}

/-- A pointwise relation between two lists transfers to their images under compatible maps. -/
theorem forall₂_map_of {α β γ δ : Type*} {R : α → β → Prop} {S : γ → δ → Prop} {f : α → γ} {g : β → δ} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → (∀ x e, R x e → e ∈ l₂ → S (f x) (g e)) →
      List.Forall₂ S (l₁.map f) (l₂.map g)
  | [], [], _, _ => List.Forall₂.nil
  | x :: _, e :: _, List.Forall₂.cons h hl, H =>
    List.Forall₂.cons (H x e h List.mem_cons_self)
      (forall₂_map_of hl fun x' e' h' he' => H x' e' h' (List.mem_cons_of_mem _ he'))

/-- The passage tokens read the passage of a symmetric word through a general letter. -/
theorem plT_rd (hk : 0 < s.kdim) (hb : BasisOK (s := s) (A := A) bas) (hA : ActAll s)
    (hns : s.nsym ≤ s.dims.length) {Dt : M.WData} (hD : Dt.Matches) (hS : M.SlotsRead) (U : Word s.Sym)
    (L : s.Sym ⊕ s.Rem) : RdEv M (plT s bas U L) (Dt.P.passLetter U L) := by
  refine cabT_rd M hk hb hA hns (M.ol_gl L) (by simp) (fun c hc => by
    simp at hc; subst hc; exact ⟨hA _ (gc_le hns L), Shape.le_ncode (gc_le hns L)⟩) _ _ (fun b => ?_) U
  refine rd_slot ?_ ?_ (M.read_letter hD b L)
  · rcases L with a | l
    · exact (hS.swap b a).1
    · exact (hS.remPass b l).1
  · rcases L with a | l
    · exact (hS.swap b a).2.1
    · exact (hS.remPass b l).2.1

/-- A pointwise relation between two lists transfers to their flat maps under compatible maps. -/
theorem forall₂_flatMap_of {α β γ δ : Type*} {R : α → β → Prop} {S : γ → δ → Prop} {f : α → List γ}
    {g : β → List δ} : ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ →
      (∀ x e, R x e → List.Forall₂ S (f x) (g e)) → List.Forall₂ S (l₁.flatMap f) (l₂.flatMap g)
  | [], [], _, _ => List.Forall₂.nil
  | x :: _, e :: _, List.Forall₂.cons h hl, H => by
    simp only [List.flatMap_cons]
    exact List.rel_append (H x e h) (forall₂_flatMap_of hl H)

/-- The associator is read by the flat projection program of the joined letter list. -/
theorem rd_assoc' (hk : 0 < s.kdim) {X Y Z : M.C} {lX lY lZ : List ℕ} (hX : M.r.ol X = lX)
    (hY : M.r.ol Y = lY) (hZ : M.r.ol Z = lZ) (hXn : lX ≠ []) (aX : ActOK (s := s) lX)
    (aY : ActOK (s := s) lY) (aZ : ActOK (s := s) lZ) :
    RdEv M (tFP s (lX ++ (lY ++ lZ))) (α_ X Y Z).hom := by
  subst hX hY hZ; exact rd_assoc hk X Y Z hXn aX aY aZ

/-- The inverse associator is read by the adjoint of the flat projection program. -/
theorem rd_assocInv' (hk : 0 < s.kdim) {X Y Z : M.C} {lX lY lZ : List ℕ} (hX : M.r.ol X = lX)
    (hY : M.r.ol Y = lY) (hZ : M.r.ol Z = lZ) (hXn : lX ≠ []) (aX : ActOK (s := s) lX)
    (aY : ActOK (s := s) lY) (aZ : ActOK (s := s) lZ) :
    RdEv M (tAdj (tFP s (lX ++ (lY ++ lZ)))) (α_ X Y Z).inv := by
  subst hX hY hZ; exact rd_assocInv hk X Y Z hXn aX aY aZ

/-- Left whiskering of a map read by `T` is read by the left whiskering program. -/
theorem rd_wl' (hk : 0 < s.kdim) {X Y Z : M.C} {g : Y ⟶ Z} {T : List MTok} {lX lZ : List ℕ}
    (hg : RdEv M T g) (hX : M.r.ol X = lX) (hZ : M.r.ol Z = lZ) (hXn : lX ≠ []) (aX : ActOK (s := s) lX)
    (aZ : ActOK (s := s) lZ) : RdEv M (tWl s lX lZ T) (X ◁ g) := by
  subst hX hZ; exact rd_wl hk X hg hXn aX aZ

/-- Right whiskering of a map read by `T` is read by the right whiskering program. -/
theorem rd_wr' (hk : 0 < s.kdim) {X Y Z : M.C} {f : X ⟶ Y} {T : List MTok} {lY lZ : List ℕ}
    (hf : RdEv M T f) (hY : M.r.ol Y = lY) (hZ : M.r.ol Z = lZ) (hYn : lY ≠ []) (hZn : lZ ≠ [])
    (aY : ActOK (s := s) lY) (aZ : ActOK (s := s) lZ) : RdEv M (tWr s lY lZ T) (f ▷ Z) := by
  subst hY hZ; exact rd_wr hk Z hf hYn hZn aY aZ

/-- A block read by tokens: the same remainder and word, and tokens reading its map. -/
def BlkRd {X : M.C} (p : Block M.R M.D X) (q : Option s.Rem × Word s.Sym × List MTok) : Prop :=
  p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ RdEv M q.2.2 p.2.2

/-- **The block tokens read the transitions** `E_{iU;Y}`. -/
theorem encT_rd (hk : 0 < s.kdim) (hb : BasisOK (s := s) (A := A) bas) (hA : ActAll s)
    (hns : s.nsym ≤ s.dims.length) {Dt : M.WData} (hD : Dt.Matches) (hS : M.SlotsRead) :
    ∀ (Y : Word (s.Sym ⊕ s.Rem)) (i : Option s.Rem) (U : Word s.Sym),
      List.Forall₂ (BlkRd (M := M)) (enc Dt.P Dt.E Y i U) (encT s bas Y i U)
  | .empty, i, U => by
    refine List.Forall₂.cons ⟨rfl, rfl, ?_⟩ List.Forall₂.nil
    have := rd_ru (M := M) hk hb (hA 0 (Nat.zero_le _)) (normal M.R M.D i U)
      (by rw [M.ol_normal]; simp [Shape.rl]) (by rw [M.ol_normal]; exact (actOK_rl hA hns i).append (actOK_sl hA hns U))
    rw [M.ol_normal] at this
    exact this
  | .letter (.inl a), i, U => by
    refine List.Forall₂.cons ⟨rfl, rfl, ?_⟩ List.Forall₂.nil
    have aL : ActOK (s := s) [s.gc (.inl a)] := actOK_gl hA hns (.letter (.inl a))
    exact rd_comp (rd_assoc' hk (M.ol_rem i) (M.ol_real U) (M.ol_gl _) (s.rl_ne i) (actOK_rl hA hns i)
        (actOK_sl hA hns U) aL)
      (rd_wl' hk (plT_rd hk hb hA hns hD hS U (.inl a)) (M.ol_rem i)
        (by rw [M.r.ol_tensor, M.ol_real, M.ol_real]; rfl) (s.rl_ne i) (actOK_rl hA hns i) (aL.append (actOK_sl hA hns U)))
  | .letter (.inr l), i, U => by
    refine forall₂_map_of (hD.blocks i l) fun x e h he => ?_
    obtain ⟨k, V, f⟩ := x
    obtain ⟨rfl, rfl, hf⟩ := h
    refine ⟨rfl, rfl, ?_⟩
    have aL : ActOK (s := s) [s.gc (.inr l)] := actOK_gl hA hns (.letter (.inr l))
    have aR := actOK_rl hA hns i
    have aU := actOK_sl hA hns U
    have aK := actOK_rl hA hns (s.odec e.1)
    have aV := actOK_sl hA hns (s.canonS e.2.1)
    have hsl := hS.block i l e he
    refine rd_comp (rd_assoc' hk (M.ol_rem i) (M.ol_real U) (M.ol_gl _) (s.rl_ne i) aR aU aL)
      (rd_comp (rd_wl' hk (plT_rd hk hb hA hns hD hS U (.inr l)) (M.ol_rem i)
        (by rw [M.r.ol_tensor, M.ol_gl, M.ol_real]) (s.rl_ne i) aR (aL.append aU))
      (rd_comp (rd_assocInv' hk (M.ol_rem i) (M.ol_gl _) (M.ol_real U) (s.rl_ne i) aR aL aU)
      (rd_comp (rd_wr' hk (rd_slot hsl.1 hsl.2.1 hf) (M.ol_normal _ _) (M.ol_real U)
        (by simp [nl, Shape.rl]) (s.sl_ne U) (aK.append aV) aU)
      (rd_assoc' hk (M.ol_rem _) (M.ol_real _) (M.ol_real U) (s.rl_ne _) aK aV aU))))
  | .tensor Y₁ Y₂, i, U => by
    refine forall₂_flatMap_of (encT_rd hk hb hA hns hD hS Y₁ i U) fun p e h => ?_
    obtain ⟨k, V, f⟩ := p
    obtain ⟨k', V', T⟩ := e
    obtain ⟨rfl, rfl, hf⟩ := h
    refine forall₂_map_of (encT_rd hk hb hA hns hD hS Y₂ k V) fun q eq h' _ => ?_
    obtain ⟨h1, h2, hq⟩ := h'
    refine ⟨h1, h2, ?_⟩
    have aN := (actOK_rl hA hns i).append (actOK_sl hA hns U)
    have aN' := (actOK_rl hA hns k).append (actOK_sl hA hns V)
    exact rd_comp (rd_assocInv' hk (M.ol_normal i U) (M.ol_greal Y₁) (M.ol_greal Y₂)
        (by simp [nl, Shape.rl]) aN (actOK_gl hA hns Y₁) (actOK_gl hA hns Y₂))
      (rd_comp (rd_wr' hk hf (M.ol_normal k V) (M.ol_greal Y₂) (by simp [nl, Shape.rl]) (s.gl_ne Y₂)
        aN' (actOK_gl hA hns Y₂)) hq)

/-- **The encoding tokens read the encoding** `E_X`. -/
theorem encsT_rd (hk : 0 < s.kdim) (hb : BasisOK (s := s) (A := A) bas) (hA : ActAll s)
    (hns : s.nsym ≤ s.dims.length) {Dt : M.WData} (hD : Dt.Matches) (hS : M.SlotsRead)
    (X : Word (s.Sym ⊕ s.Rem)) : List.Forall₂ (BlkRd (M := M)) (encodings Dt.P Dt.E X) (encsT s bas X) := by
  refine forall₂_map_of (encT_rd hk hb hA hns hD hS X none .empty) fun p q h _ => ?_
  obtain ⟨h1, h2, hq⟩ := h
  refine ⟨h1, h2, rd_comp ?_ hq⟩
  have h0 := hA 0 (Nat.zero_le _)
  have a0 : ActOK (s := s) [0] := fun c hc => by simp at hc; subst hc; exact ⟨h0, Nat.zero_le _⟩
  have aX := actOK_gl hA hns X
  have h1 := rd_luI (M := M) hk hb h0 (real (gl M.R M.D) X) (by rw [M.ol_greal]; exact s.gl_ne X)
    (by rw [M.ol_greal]; exact aX)
  rw [M.ol_greal] at h1
  have h2 := rd_ruI (M := M) hk hb h0 (𝟙_ M.C) (by rw [M.ol_unit]; simp) (by rw [M.ol_unit]; exact a0)
  rw [M.ol_unit] at h2
  exact rd_comp h1 (rd_wr' hk h2 (by rw [M.r.ol_tensor, M.ol_unit]; rfl) (M.ol_greal X) (by simp)
    (s.gl_ne X) (a0.append a0) aX)

end Model

end SymPlGH.Decision.Compile.Bal.RowsRd
