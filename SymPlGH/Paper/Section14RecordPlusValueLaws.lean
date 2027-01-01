module

public import SymPlGH.Paper.Section14RecordPlusValueDatum
public import SymPlGH.Paper.Section14RecordPlusExpand
public import SymPlGH.Paper.Section14RecordPlusBankBend

/-!
# The laws of the kit at the expansion (Section 14.10, 'The expansion of the closed diagram')

"Each replacement is the definition of what it replaces." For a kit `K` of the wire system at `W`, the data `P` of
the expansion and its catalogue `Cat`, these are the laws by which the nodes of the expressions that hide colour wires
are their expansions in the local tensors of the datum. A wire type `c` of the kit is the string `wk c` of letters of
the datum (`KitAtDims`); the local tensors of the datum are values on strings of its letters, read in `ℂ`
(`couponVal`, `tableVal`), and the pieces of the expansion are written with the operations of the values:

* the crossing of a colour letter `A` (a colour wire of a side or its dual) with a string `Y` from its right,
  `Y A → A Y`, by the crossing coupon (`passV`); from its left, `A Y → Y A`, the crossing at `Y^∨` between the cup and
  the pairing of `Y` (`crossPinvV`), the colour never bent; and the crossings of a list of strings one after the other
  (`crossLeftV`, `crossRightV`);
* `KitAtFixed`: a fixed tensor of the kit is the coupon of the catalogue that names it;
* `KitAtPast`: the map `β` of a single wire past a bank wire is the transport coupon of the catalogue (`transV`),
  and its inverse the transport past the dual between the cup and the pairing (`transInvV`);
* `KitAtTransport`: the map `β` of a string `X` past a displacement wire `M` (`X M → N X`) is the inclusion of `M` into
  the matrices `[A^∨, A]` of the colour wire of its side, the string crossing the leg `A^∨` and then the leg `A` from
  the right, and the adjoint of the inclusion of `N` (`betaV`); its inverse (`M X → X N`) is the inclusion, the legs `A`
  and then `A^∨` crossing the string from the left, and the adjoint of an inclusion (`betaInvV`);
* `KitAtBent`: at a bank wire spelled as a dual current, the inverse map `β` is the transport with its current legs
  bent (`currentBendV`);
* `KitAtDetached`: the map `φ_ψ` of a detached tree on the wire `M` is the inclusion of `M`, the tree of `ψ`
  (`treeV`) hung from the equality tensor of one leg between the legs `A^∨` and `A`, the loop `A` passing the string of
  the tree from its right, and the pairing of the loop (`phiV`);
* `KitAtTransFold`: the transport of the catalogue past a concatenation is the composite of the transports past
  its two parts, over the current carried between them;
* `PassAppendLaw`: the crossings of the colour with a list of strings depend only on the string of the list;
* `KitAtConst`: the fixed scalars taken out are nonzero; `c_N` of (B2) is the scalar `vacScalar N`, `d^{-1/2}` of the
  displacement wire of the wire type `w` the scalar `dispScalar w`, the scalar `j` of the entrance the scalar
  `entScalar j`, and the scalar of the transport of the pair `k` of currents the scalar `transScalar k`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Exist
open scoped BigOperators

variable {P : PlusData} (Cat : PlusCatalogue P) (dimE : ℕ → ℕ)

/-! ## The crossings -/

/-- **The crossing of the colour letter `(s, c)` with a string from its right**, `Y A_c → A_c Y`: the crossing coupon
of the catalogue. -/
def PlusCatalogue.passV (s c : Bool) (Y : Word) : NVal :=
  tableVal (P := P) Cat.crossLabel (Y ++ [Cat.colourLetter s c]) (Cat.colourLetter s c :: Y)

/-- **The crossing from the left**, `A_c Y → Y A_c`: the cup of `Y`, the crossing at `Y^∨`, the pairing of `Y`; the
colour is never bent. -/
def PlusCatalogue.crossPinvV (s c : Bool) (Y : Word) : NVal :=
  NVal.comp dimE (NVal.tensor (NVal.cupOf Y) (NVal.tensor (NVal.idOn [Cat.colourLetter s c]) (NVal.idOn Y)))
    (NVal.comp dimE (NVal.tensor (NVal.idOn Y) (NVal.tensor (Cat.passV s c (WordNode.dualWord Y)) (NVal.idOn Y)))
      (NVal.tensor (NVal.idOn Y) (NVal.tensor (NVal.idOn [Cat.colourLetter s c]) (NVal.capOf Y))))

/-- The crossing of the colour letter `(s, c)` with a string from its right. -/
def PlusCatalogue.crossLeft1V (s c : Bool) (Y : Word) : NVal := Cat.passV s c Y

/-- The crossing of the colour letter `(s, c)` with a string from its left. -/
def PlusCatalogue.crossRight1V (s c : Bool) (Y : Word) : NVal := Cat.crossPinvV dimE s c Y

/-- The identity on a list of strings, one after the other (the identity of the empty string for none). -/
def idPortsV : List Word → NVal
  | [] => NVal.idOn []
  | [Y] => NVal.idOn Y
  | Y :: Ys => NVal.tensor (NVal.idOn Y) (idPortsV Ys)

/-- The crossings from the right with a list of strings given in reverse, the last first. -/
def PlusCatalogue.crossLeftRevV (s c : Bool) : List Word → NVal
  | [] => NVal.idOn [Cat.colourLetter s c]
  | Y :: rest =>
      NVal.comp dimE (NVal.tensor (idPortsV rest.reverse) (Cat.crossLeft1V s c Y))
        (NVal.tensor (PlusCatalogue.crossLeftRevV s c rest) (NVal.idOn Y))

/-- **The crossing of a colour letter with a list of strings from its right**, the last first. -/
def PlusCatalogue.crossLeftV (s c : Bool) (Ys : List Word) : NVal := Cat.crossLeftRevV dimE s c Ys.reverse

/-- **The crossing of a colour letter with a list of strings from its left**, the first first. -/
def PlusCatalogue.crossRightV (s c : Bool) : List Word → NVal
  | [] => NVal.idOn [Cat.colourLetter s c]
  | Y :: Ys =>
      NVal.comp dimE (NVal.tensor (Cat.crossRight1V dimE s c Y) (idPortsV Ys))
        (NVal.tensor (NVal.idOn Y) (PlusCatalogue.crossRightV s c Ys))

/-! ## The trees -/

/-- The value of an optional coupon between two strings (zero where there is none). -/
def optVal (k : Option (Fin P.R.signature.coupons)) (U V : Word) : NVal :=
  match k with
  | some k => couponVal k U V
  | none => ⟨U, V, fun _ _ => 0⟩

/-- **A listed readout with `d` absorbed crossings** on the node `p`, from the colour wire of the side `s`, read on
the dual of the string of `p` (`PlusCatalogue.readoutMap`): the readout on the dual of its wire, and for an absorbed
crossing by `X` the cup of `X^∨` and the colour passing `X^∨` from its left. -/
def PlusCatalogue.readoutV (ws : WordProgram) (s : Bool) (k : ℕ) : ℕ → ℕ → Option NVal
  | 0, _ => (Cat.readout s k).map fun kk =>
      couponVal kk [Cat.colourLetter s false] (Cat.wl (Cat.readoutWire s k))
  | d + 1, p =>
      (readoutSplit ws p).bind fun xz =>
        (PlusCatalogue.readoutV ws s k d xz.2).map fun inner =>
          NVal.comp dimE (NVal.tensor (NVal.idOn [Cat.colourLetter s false])
              (NVal.cupOf (WordNode.dualWord (Cat.flatW (ws.word xz.1)))))
            (NVal.comp dimE (NVal.tensor (Cat.crossRightV dimE s false [WordNode.dualWord (Cat.flatW (ws.word xz.1))])
                (NVal.idOn (Cat.flatW (ws.word xz.1))))
              (NVal.tensor (NVal.idOn (WordNode.dualWord (Cat.flatW (ws.word xz.1))))
                (NVal.tensor inner (NVal.idOn (Cat.flatW (ws.word xz.1))))))

mutual
/-- **The tree of a detached tree from its root leg**, from the colour wire of the side `s`, read on the dual of the
string of its items (`PlusCatalogue.treeMap`): a crossing by the string `Y` of a node puts the cup of `Y` (the inverse
passage) or of `Y^∨` (the passage) on the right of the colour and lets the colour pass that string from its left. -/
def PlusCatalogue.treeV (ws : WordProgram) (s : Bool) : RTree → Option NVal
  | .equality cs => PlusCatalogue.forestV ws s cs
  | .crossing _ p inv c =>
      (PlusCatalogue.treeV ws s c).map fun cj =>
        if inv then
          NVal.comp dimE (NVal.tensor (NVal.idOn [Cat.colourLetter s false]) (NVal.cupOf (Cat.flatW (ws.word p))))
            (NVal.comp dimE (NVal.tensor (Cat.crossRightV dimE s false [Cat.flatW (ws.word p)])
                (NVal.idOn (WordNode.dualWord (Cat.flatW (ws.word p)))))
              (NVal.tensor (NVal.idOn (Cat.flatW (ws.word p)))
                (NVal.tensor cj (NVal.idOn (WordNode.dualWord (Cat.flatW (ws.word p)))))))
        else
          NVal.comp dimE (NVal.tensor (NVal.idOn [Cat.colourLetter s false])
              (NVal.cupOf (WordNode.dualWord (Cat.flatW (ws.word p)))))
            (NVal.comp dimE (NVal.tensor (Cat.crossRightV dimE s false [WordNode.dualWord (Cat.flatW (ws.word p))])
                (NVal.idOn (Cat.flatW (ws.word p))))
              (NVal.tensor (NVal.idOn (WordNode.dualWord (Cat.flatW (ws.word p))))
                (NVal.tensor cj (NVal.idOn (Cat.flatW (ws.word p))))))
  | .readout _ k p d => Cat.readoutV dimE ws s k d p
  | .corner _ => none

/-- The further legs of an equality tensor from its leg above, in the reverse order (`PlusCatalogue.forestMap`). -/
def PlusCatalogue.forestV (ws : WordProgram) (s : Bool) : RForest → Option NVal
  | .nil => none
  | .cons t .nil => PlusCatalogue.treeV ws s t
  | .cons t rest =>
      (Cat.eqDup s).bind fun kd =>
        (PlusCatalogue.treeV ws s t).bind fun tj =>
          (PlusCatalogue.forestV ws s rest).map fun rj =>
            NVal.comp dimE
              (couponVal kd [Cat.colourLetter s false] [Cat.colourLetter s false, Cat.colourLetter s false])
              (NVal.tensor rj tj)
end

/-- The strings of the ports of a list of items: a node of the program in the letters of the datum or its dual, or the
letters of a single letter one by one. -/
def PlusCatalogue.portWords (ws : WordProgram) (l : List Item) : List Word :=
  l.flatMap fun it => match it with
    | .node i b => [if b then WordNode.dualWord (Cat.flatW (ws.word i)) else Cat.flatW (ws.word i)]
    | .wire a => (Cat.wl a).map fun x => [x]

/-! ## The maps of the system -/

/-- **The transport of a bank wire past one letter** `Y`, `Y (M, false) → (N, false) Y`: the transport coupon. -/
def PlusCatalogue.transV (Y : Word) (M : ℕ) : NVal :=
  tableVal (P := P) Cat.transLabel (Y ++ [(M, false)]) ((Cat.trW Y M, false) :: Y)

/-- **Its inverse**, `(M, false) Y → Y (N, false)`: the cup of `Y`, the transport past `Y^∨`, the pairing of `Y`. -/
def PlusCatalogue.transInvV (Y : Word) (M : ℕ) : NVal :=
  NVal.comp dimE (NVal.tensor (NVal.cupOf Y) (NVal.tensor (NVal.idOn [(M, false)]) (NVal.idOn Y)))
    (NVal.comp dimE (NVal.tensor (NVal.idOn Y) (NVal.tensor (Cat.transV (WordNode.dualWord Y) M) (NVal.idOn Y)))
      (NVal.tensor (NVal.idOn Y)
        (NVal.tensor (NVal.idOn [(Cat.trW (WordNode.dualWord Y) M, false)]) (NVal.capOf Y))))

/-- **The map `β` of a string `X` past the wire `m`**, `X m → nn X`. -/
def PlusCatalogue.betaV (X : Word) (m nn : Letter) : NVal :=
  NVal.comp dimE (NVal.tensor (NVal.idOn X)
      (optVal (Cat.inclusion (Cat.side m) m) (Cat.wl m)
        [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false]))
    (NVal.comp dimE (NVal.tensor (Cat.crossLeftV dimE (Cat.side m) true [X])
        (NVal.idOn [Cat.colourLetter (Cat.side m) false]))
      (NVal.comp dimE (NVal.tensor (NVal.idOn [Cat.colourLetter (Cat.side m) true])
          (Cat.crossLeftV dimE (Cat.side m) false [X]))
        (NVal.tensor (optVal (Cat.inclusionAdj (Cat.side m) nn)
            [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] (Cat.wl nn))
          (NVal.idOn X))))

/-- **The inverse map**, `m X → X nn`. -/
def PlusCatalogue.betaInvV (X : Word) (m nn : Letter) : NVal :=
  NVal.comp dimE (NVal.tensor (optVal (Cat.inclusion (Cat.side m) m) (Cat.wl m)
        [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false])
      (NVal.idOn X))
    (NVal.comp dimE (NVal.tensor (NVal.idOn [Cat.colourLetter (Cat.side m) true])
        (Cat.crossRightV dimE (Cat.side m) false [X]))
      (NVal.comp dimE (NVal.tensor (Cat.crossRightV dimE (Cat.side m) true [X])
          (NVal.idOn [Cat.colourLetter (Cat.side m) false]))
        (NVal.tensor (NVal.idOn X) (optVal (Cat.inclusionAdj (Cat.side m) nn)
          [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] (Cat.wl nn)))))

/-- **The map `φ_ψ` of a detached tree** with the tree value `tm` and the strings `Ys` of the ports of its items, on the
wire `m`. -/
def PlusCatalogue.phiV (m : Letter) (tm : NVal) (Ys : List Word) : NVal :=
  NVal.comp dimE (optVal (Cat.inclusion (Cat.side m) m) (Cat.wl m)
      [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false])
    (NVal.comp dimE (NVal.tensor (NVal.idOn [Cat.colourLetter (Cat.side m) true])
        (NVal.tensor (NVal.comp dimE (optVal (Cat.eqOne (Cat.side m)) [] [Cat.colourLetter (Cat.side m) false]) tm)
          (NVal.idOn [Cat.colourLetter (Cat.side m) false])))
      (NVal.comp dimE (NVal.tensor (NVal.idOn [Cat.colourLetter (Cat.side m) true])
          (Cat.crossLeftV dimE (Cat.side m) false Ys))
        (NVal.tensor (optVal (Cat.eqTwo (Cat.side m))
          [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] []) (idPortsV Ys))))

/-! ## The spelling of the readout leaves -/

/-- **A listed readout with `d` absorbed crossings spells the string of its node**: with no crossing, the string of
the readout's wire is the dual of the string of the node; with `d + 1`, the node is `X^∨ Z X` for the string `X` of the last
crossing and a node `Z` spelled by the readout with `d` crossings. -/
def PlusCatalogue.ReadSpell (Cat : PlusCatalogue P) (ws : WordProgram) (s : Bool) (k : ℕ) : ℕ → ℕ → Prop
  | 0, p => Cat.wl (Cat.readoutWire s k) = WordNode.dualWord (Cat.flatW (ws.word p))
  | d + 1, p => ∀ xz, readoutSplit ws p = some xz →
      Cat.flatW (ws.word p) = WordNode.dualWord (Cat.flatW (ws.word xz.1)) ++
        (Cat.flatW (ws.word xz.2) ++ Cat.flatW (ws.word xz.1)) ∧ PlusCatalogue.ReadSpell Cat ws s k d xz.2

mutual
/-- **The readout leaves of a tree spell the strings of their nodes.** -/
def RTree.SpellsV (Cat : PlusCatalogue P) (ws : WordProgram) (s : Bool) : RTree → Prop
  | .equality cs => RForest.SpellsV Cat ws s cs
  | .crossing _ _ _ c => RTree.SpellsV Cat ws s c
  | .readout _ k p d => Cat.ReadSpell ws s k d p
  | .corner _ => True

/-- The readout leaves of a forest spell the strings of their nodes. -/
def RForest.SpellsV (Cat : PlusCatalogue P) (ws : WordProgram) (s : Bool) : RForest → Prop
  | .nil => True
  | .cons t rest => RTree.SpellsV Cat ws s t ∧ RForest.SpellsV Cat ws s rest
end

/-! ## The laws -/

variable (K : RecordKit) (wk : ℕ → Word)

/-- `V` read on the expansion as the value `N` of the datum. -/
abbrev ReadsV (V N : NVal) : Prop := V.ReadsAs (RingHom.id ℂ) dimE wk 1 N.f

/-- **The wire types of the kit are strings of letters of the datum**: the dimension of a wire type is the number of
assignments of its string, the catalogue spells a letter of the kit as the string of its wire type (the genuine dual
for a dual letter), the letters listed by the catalogue have the dimensions `dimE`, and the cups and pairings of the
datum are genuine. -/
structure KitAtDims : Prop where
  dim : K.A.dim = wholeDim dimE wk
  wl : ∀ a, Cat.wl a = wholeWord wk a
  fits : ∀ a ∈ Cat.letters, P.R.letterDim (P.X.letterOf a) = dimE a.1 ∧
    P.R.letterDim (P.X.letterOf (a.1, !a.2)) = dimE a.1
  wl_mem : ∀ a, ∀ x ∈ Cat.wl a, x ∈ Cat.letters
  turns : GenuineTurns P.R.letterDim P.matC P.X dimE

/-- **The fixed tensors of the kit are the coupons of the catalogue** (the boxes of the entrance and the maps of their
base-vector forms, the base vectors, the maps `R` and `R*`). -/
def KitAtFixed : Prop :=
  ∀ (t : ℕ) (U V : Word) (k : Fin P.R.signature.coupons), Cat.fixed t U V = some k →
    ReadsV dimE wk ⟨U, V, K.A.coupon t U V⟩ (couponVal k (Cat.flatW U) (Cat.flatW V))

/-- **The map `β` of a single wire past a bank wire is the transport coupon of the catalogue**: for a wire type of
the bank `M` (its letter `K.wire w` spelled `(M, false)`) the map `β` (`inv = false`) goes from `W (K.wire w)` to
`nn W`, `nn` spelled `(trW Y M, false)` for the expansion `Y` of `W`, and is `transV`; its inverse goes from
`(K.wire w) W` to `W nn`, `nn`
spelled `(trW Y^∨ M, false)`, and is `transInvV`. -/
def KitAtPast : Prop :=
  ∀ (W : Word) (w : ℕ) (inv : Bool), W.length = 1 →
    (K.transport W w inv).src = (if inv then [K.wire w] ++ W else W ++ [K.wire w]) ∧
    ∀ M : ℕ, Cat.wl (K.wire w) = [(M, false)] → Cat.bank M →
      if inv then ∃ nn : Letter, Cat.wl nn = [(Cat.trW (WordNode.dualWord (Cat.flatW W)) M, false)] ∧
          (K.transport W w inv).tgt = W ++ [nn] ∧
          ReadsV dimE wk (K.transport W w inv) (Cat.transInvV dimE (Cat.flatW W) M)
        else ∃ nn : Letter, Cat.wl nn = [(Cat.trW (Cat.flatW W) M, false)] ∧
          (K.transport W w inv).tgt = [nn] ++ W ∧
          ReadsV dimE wk (K.transport W w inv) (Cat.transV (Cat.flatW W) M)

/-- **The transport law**: for every string `W` and a wire `w` of the bank `M` (its letter `K.wire w` spelled
`(M, false)`), the map `β` (`inv = false`) goes from `W (K.wire w)` to `nn W`, `nn` spelled `(trW Y M, false)` for the
expansion `Y` of `W`, and is the transport `transV` of the table; its inverse goes from `(K.wire w) W` to `W nn`, `nn`
spelled `(trW Y^∨ M, false)`, and is `transInvV`. -/
def KitAtTransport : Prop :=
  ∀ (W : Word) (w : ℕ) (inv : Bool),
    (K.transport W w inv).src = (if inv then [K.wire w] ++ W else W ++ [K.wire w]) ∧
    ∀ M : ℕ, Cat.wl (K.wire w) = [(M, false)] → Cat.bank M →
      if inv then ∃ nn : Letter, Cat.wl nn = [(Cat.trW (WordNode.dualWord (Cat.flatW W)) M, false)] ∧
          (K.transport W w inv).tgt = W ++ [nn] ∧
          ReadsV dimE wk (K.transport W w inv) (Cat.transInvV dimE (Cat.flatW W) M)
        else ∃ nn : Letter, Cat.wl nn = [(Cat.trW (Cat.flatW W) M, false)] ∧
          (K.transport W w inv).tgt = [nn] ++ W ∧
          ReadsV dimE wk (K.transport W w inv) (Cat.transV (Cat.flatW W) M)

/-- **The law of the bent transports**: at a wire `w` with an inclusion in the catalogue (a bank wire), spelled as the
dual current `(N, true)`, the inverse map
`β` past `W` goes from `(K.wire w) W` to `W nn`, `nn` spelled as the dual of the current `M` carried back across the
dual of the expansion `Y` of `W` (when `M` is a bank current and its transport past `Y` is `N`), and is the transport
`transV Y M : Y M → N Y` with its two current legs bent (`currentBendV`). -/
def KitAtBent : Prop :=
  ∀ (W : Word) (w : ℕ) (N : ℕ), (Cat.inclusion (Cat.side (K.wire w)) (K.wire w)).isSome →
    Cat.wl (K.wire w) = [(N, true)] →
    Cat.bank (Cat.trW (WordNode.dualWord (Cat.flatW W)) N) →
    Cat.trW (Cat.flatW W) (Cat.trW (WordNode.dualWord (Cat.flatW W)) N) = N →
    (K.transport W w true).src = K.wire w :: W ∧
    ∃ nn : Letter, Cat.wl nn = [(Cat.trW (WordNode.dualWord (Cat.flatW W)) N, true)] ∧
      (K.transport W w true).tgt = W ++ [nn] ∧
      ReadsV dimE wk (K.transport W w true)
        (currentBendV dimE (Cat.transV (Cat.flatW W) (Cat.trW (WordNode.dualWord (Cat.flatW W)) N)) (Cat.flatW W) N
          (Cat.trW (WordNode.dualWord (Cat.flatW W)) N))

/-- **The law of the detached trees**: the map `φ_ψ` on the wire `w` goes from the letter `K.wire w`; when the
inclusion of the wire is in the catalogue (a bank wire), for a tree with its items, its readout leaves spelling the
strings of their nodes, the string of the dual items as its target, and its value from the root leg (`treeV`), it is
`phiV` on the ports of the dual items. -/
def KitAtDetached : Prop :=
  ∀ (ws : WordProgram) (t : RTree) (w : ℕ), (K.detached t ws w).src = [K.wire w] ∧
    ((Cat.inclusion (Cat.side (K.wire w)) (K.wire w)).isSome →
    ∀ (l : List Item) (tm : NVal), t.items = some l → t.SpellsV Cat ws (Cat.side (K.wire w)) →
      (K.detached t ws w).tgt = itemsWord ws (dualItems l) → Cat.treeV dimE ws (Cat.side (K.wire w)) t = some tm →
      ReadsV dimE wk (K.detached t ws w) (Cat.phiV dimE (K.wire w) tm (Cat.portWords ws (dualItems l))))

/-- **The index of the constant `c_N` of (B2)** among the fixed scalars of the kit: the scalar of the emitted vector
of the vacuum of the bank letter `N`. -/
def vacScalar (N : ℕ) : ℕ := 4 * N

/-- **The index of the scalar `d^{-1/2}`** of the maps `φ_ψ` of Lemma 14.22 on the displacement wire of the wire type
`w`, `d` its dimension. -/
def dispScalar (w : ℕ) : ℕ := 4 * w + 1

/-- **The index of the scalar `j` of the entrance** (the normalisation of the vertices and the edges) among the fixed
scalars of the kit. -/
def entScalar (j : ℕ) : ℕ := 4 * j + 2

/-- **The index of the scalar of a transport** `σ_M / σ_N` among the fixed scalars of the kit, `k` numbering the pairs
of the current `M` and the transported current `N`. -/
def transScalar (k : ℕ) : ℕ := 4 * k + 3

/-- **The fixed scalars taken out are nonzero**: the first `m` constants of the kit. -/
def KitAtConst (m : ℕ) : Prop := ∀ c < m, K.const c ≠ 0

/-- **The transport of the catalogue along a concatenation** (Section 14.10): the transported current is a fold over
the letters (`trW_nil`, `trW_append`), the bank is closed under transport (`bank_trW`), its currents are listed letters (`bank_letters`), the transport past no letter
is the identity of the current (`transV_nil`), and the transport past `X Z` is the transport past `Z` followed by the
transport past `X` of the current carried past `Z` (`transV_append`). -/
structure KitAtTransFold : Prop where
  trW_nil : ∀ M, Cat.trW [] M = M
  trW_append : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M)
  bank_trW : ∀ (Y : Word) (M : ℕ), Cat.bank M → Cat.bank (Cat.trW Y M)
  bank_letters : ∀ M, Cat.bank M → (M, false) ∈ Cat.letters
  transV_nil : ∀ M, Cat.bank M → NVal.EqOn dimE (Cat.transV [] M) (NVal.idOn [(M, false)])
  transV_append : ∀ (X Z : Word) (M : ℕ), (∀ a ∈ X ++ Z, a.1 ∈ Cat.oldNames) → Cat.bank M →
    NVal.EqOn dimE (Cat.transV (X ++ Z) M)
      (NVal.comp dimE (NVal.tensor (NVal.idOn X) (Cat.transV Z M))
        (NVal.tensor (Cat.transV X (Cat.trW Z M)) (NVal.idOn Z)))

/-- **The crossings of the colour with a list of strings depend only on its string** (Section 14.10): for two lists
with the same string, of letters with the property `old`, the crossings of the colour from the right agree. -/
def PassAppendLaw (old : Letter → Prop) : Prop :=
  ∀ (s : Bool) (Ys Zs : List Word), Ys.flatten = Zs.flatten → (∀ a ∈ Ys.flatten, old a) →
    NVal.EqOn dimE (Cat.crossLeftV dimE s false Ys) (Cat.crossLeftV dimE s false Zs)

/-- **The laws of the kit at the expansion.** -/
structure KitAtLaws (m : ℕ) : Prop where
  dims : KitAtDims Cat dimE K wk
  fixed : KitAtFixed Cat dimE K wk
  past : KitAtPast Cat dimE K wk
  transport : KitAtTransport Cat dimE K wk
  bent : KitAtBent Cat dimE K wk
  detached : KitAtDetached Cat dimE K wk
  const : KitAtConst K m
  fold : KitAtTransFold Cat dimE
  pass : PassAppendLaw Cat dimE (fun a => a.1 ∈ Cat.oldNames)

end SymPlGH.Paper.Section14Record
