import Lean
import Blaster.Command.Options
import Blaster.Smt.Syntax

open Lean Meta

namespace Blaster.Smt

/-! ## Lean Inductive types having an Smt counterpart -/

/-! Create a reserve smt symbol for `s` -/
def mkReservedSymbol (s : String) : SmtSymbol := .ReservedSymbol s

/-! Create a normal smt symbol for `s` -/
def mkNormalSymbol (s : String) : SmtSymbol := .NormalSymbol s

/-! ## Builtin Smt sort names. -/

/-! Smt Int symbol. -/
def intSymbol : SmtSymbol := mkReservedSymbol "Int"

/-! Smt Bool symbol. -/
def boolSymbol : SmtSymbol := mkReservedSymbol "Bool"

/-! Smt Prop symbol. -/
def propSymbol : SmtSymbol := mkReservedSymbol "Prop"

/-! Smt String symbol. -/
def stringSymbol : SmtSymbol := mkReservedSymbol "String"

/-! Smt Nat symbol. -/
def natSymbol : SmtSymbol := mkReservedSymbol "Nat"

/-! Smt Empty symbol. -/
def emptySymbol : SmtSymbol := mkReservedSymbol "Empty"

/-! Smt PEmpty symbol. -/
def pemptySymbol : SmtSymbol := mkReservedSymbol "PEmpty"

/-! Smt BitVec symbol. -/
def bitVecSymbol : SmtSymbol := mkReservedSymbol "BitVec"

/-! ## Builtin Smt sorts. -/

/-! Smt Int Sort. -/
def intSort : SortExpr := .SymbolSort intSymbol

/-! Smt Bool Sort. -/
def boolSort : SortExpr := .SymbolSort boolSymbol

/-! Smt Prop Sort.
    NOTE: This sort is defined during translation whenever required.
    (see function `definePropSort`)
-/
def propSort : SortExpr := .SymbolSort propSymbol

/-! Smt String Sort. -/
def stringSort : SortExpr := .SymbolSort stringSymbol

/-! Smt Param Sort instance. -/
@[always_inline, inline]
def paramSort (s : SmtSymbol) (args : Array SortExpr) : SortExpr :=
  .ParamSort s args

/-! Smt Array Sort -/
def arraySort (args: Array SortExpr) : SortExpr :=
  paramSort (mkReservedSymbol "Array") args

/-! Smt Nat Sort.
    NOTE: This sort is defined during translation whenever required.
    (see function `defineNatSort`)
-/
def natSort : SortExpr := .SymbolSort natSymbol

/-! Smt Empty Sort.
    NOTE: This sort is declared during translation whenever required.
    (see function `defineEmptySort`)
-/
def emptySort : SortExpr := .SymbolSort emptySymbol

/-! Smt PEmpty Sort.
    NOTE: This sort is declared during translation whenever required.
    (see function `definePEmptySort`)
-/
def pemptySort : SortExpr := .SymbolSort pemptySymbol

/-! Smt BitVec Sort of size n -/
def bitVecSort (n : UInt32) : SortExpr := .IndexSort bitVecSymbol #[.NumeralIndex n]

-- TODO: add other sort once supported, e.g., BitVec, Unicode (for char), Seq, etc

/-! ## Builtin Smt symbols. -/

/-! equality Smt symbol. -/
def eqSymbol : SmtSymbol := mkReservedSymbol "="

/-! Boolean `not` Smt symbol -/
def notSymbol : SmtSymbol := mkReservedSymbol "not"

/-! Boolean `and` Smt symbol. -/
def andSymbol : SmtSymbol := mkReservedSymbol "and"

/-! Boolean `or` Smt symbol. -/
def orSymbol : SmtSymbol := mkReservedSymbol "or"

/-! Implies Smt symbol. -/
def impSymbol : SmtSymbol := mkReservedSymbol "=>"

/-! Integer addition Smt symbol. -/
def addSymbol : SmtSymbol := mkReservedSymbol "+"

/-! Integer subtraction Smt symbol. -/
def subSymbol : SmtSymbol := mkReservedSymbol "-"

/-! Integer multiplication Smt symbol. -/
def mulSymbol : SmtSymbol := mkReservedSymbol "*"

/-! Integer native Smt division symbol. -/
def divSymbol : SmtSymbol := mkReservedSymbol "div"

/-! Integer native Smt modulo symbol. -/
def modSymbol : SmtSymbol := mkReservedSymbol "mod"

/-! Integer Euclidean division Smt symbol.
    NOTE: This function is defined during translation whenever required.
-/
def edivSymbol : SmtSymbol := mkReservedSymbol "@Int.ediv"

/-! Integer Euclidean modulo Smt symbol.
    NOTE: This function is defined during translation whenever required.
-/
def emodSymbol : SmtSymbol := mkReservedSymbol "@Int.emod"

/-! Integer truncate division Smt symbol.
    NOTE: This function is defined during translation whenever required.
-/
def tdivSymbol : SmtSymbol := mkReservedSymbol "@Int.tdiv"

/-! Integer truncate modulo Smt symbol.
    NOTE: This function is defined during translation whenever required.
-/
def tmodSymbol : SmtSymbol := mkReservedSymbol "@Int.tmod"

/-! Integer floor division Smt symbol.
    NOTE: This function is defined during translation whenever required.
-/
def fdivSymbol : SmtSymbol := mkReservedSymbol "@Int.fdiv"

/-! Integer floor modulo Smt symbol.
    NOTE: This function is defined during translation whenever required.
-/
def fmodSymbol : SmtSymbol := mkReservedSymbol "@Int.fmod"

/-! Integer to Nat Smt symbol.
    NOTE: This function is defined during translation whenever required.
-/
def toNatSymbol : SmtSymbol := mkReservedSymbol "@Int.toNat"

/-! Integer cast Smt symbol.
    NOTE: Only available in z3.
    This cast function is mainly used as a wrapper around power to
    to only handle positive exponentiation.
    Indeed, negative exponentiation can lead to a Real representation,
    which cannot be the case for Lean4 pow for both Int and Nat.
-/
def toIntSymbol : SmtSymbol := mkReservedSymbol "to_int"

/-! Native integer power Smt symbol. -/
def powSymbol : SmtSymbol := mkReservedSymbol "^"

/-! Integer power Smt symbol.
    NOTE: This function is defined during translation whenever required.
-/
def intPowSymbol : SmtSymbol := mkReservedSymbol "@Int.pow"

/-! Nat power Smt symbol.
    NOTE: This function is defined during translation whenever required.
-/
def natPowSymbol : SmtSymbol := mkReservedSymbol "@Nat.pow"

/-! Nat log2 Smt symbol.
    NOTE: This function is defined during translation whenever required.
-/
def natLog2Symbol : SmtSymbol := mkReservedSymbol "@Nat.log2"

/-! Nat subtraction Smt symbol.
    NOTE: This function is defined during translation whenever required.
-/
def natSubSymbol : SmtSymbol := mkReservedSymbol "@Nat.sub"

/-! Integer absolute Smt symbol. -/
def absSymbol : SmtSymbol := mkReservedSymbol "abs"

/-! less than Smt symbol. -/
def ltSymbol : SmtSymbol := mkReservedSymbol "<"

/-! less than or equal to Smt symbol. -/
def leqSymbol : SmtSymbol := mkReservedSymbol "<="

/-! if-then-else Smt symbol. -/
def iteSymbol : SmtSymbol := mkReservedSymbol "ite"

/-! underscore Smt symbol. -/
def underSymbol : SmtSymbol := mkReservedSymbol "_"

/-! select Smt symbol. -/
def selectSymbol : SmtSymbol := mkReservedSymbol "select"

/-! as-array Smt symbol. -/
def asArraySymbol : SmtSymbol := mkReservedSymbol "as-array"

/-! less than Smt symbol for String. -/
def strLtSymbol : SmtSymbol := mkReservedSymbol "str.<"

/-! less than or equal to Smt symbol for String. -/
def strLeqSymbol : SmtSymbol := mkReservedSymbol "str.<="

/-! append Smt symbol for String. -/
def strAppendSymbol : SmtSymbol := mkReservedSymbol "str.++"

/-! replace Smt symbol for String.
    NOTE: Unlike the replace Lean4 function, this function only
    replaces the first occurrence of `src` by `dst` in `s`.
    The equivalent function for Lean4 is `str.replace_all`
-/
def strReplaceSymbol : SmtSymbol := mkReservedSymbol "str.replace"

/-! replace all Smt symbol for String. -/
def strReplaceAllSymbol : SmtSymbol := mkReservedSymbol "str.replace_all"

/-! length Smt symbol for String. -/
def strLengthSymbol : SmtSymbol := mkReservedSymbol "str.len"

/-! BitVec addition Smt symbol. -/
def bvaddSymbol : SmtSymbol := mkReservedSymbol "bvadd"

/-! BitVec subtraction Smt symbol. -/
def bvsubSymbol : SmtSymbol := mkReservedSymbol "bvsub"

/-! BitVec unary minus Smt symbol. -/
def bvnegSymbol : SmtSymbol := mkReservedSymbol "bvneg"

/-! BitVec multiplication Smt symbol. -/
def bvmulSymbol : SmtSymbol := mkReservedSymbol "bvmul"

/-! BitVec unsigned division Smt symbol. -/
def bvudivSymbol : SmtSymbol := mkReservedSymbol "bvudiv"

/-! BitVec signed division Smt symbol. -/
def bvsdivSymbol : SmtSymbol := mkReservedSymbol "bvsdiv"

/-! BitVec unsigned remainder Smt symbol. -/
def bvuremSymbol : SmtSymbol := mkReservedSymbol "bvurem"

/-! BitVec signed remainder Smt symbol. -/
def bvsremSymbol : SmtSymbol := mkReservedSymbol "bvsrem"

/-! BitVec signed modulo Smt symbol. -/
def bvsmodSymbol : SmtSymbol := mkReservedSymbol "bvsmod"

/-! BitVec shift left Smt symbol. -/
def bvshlSymbol : SmtSymbol := mkReservedSymbol "bvshl"

/-! BitVec unsigned (logical) shift right Smt symbol. -/
def bvlshrSymbol : SmtSymbol := mkReservedSymbol "bvlshr"

/-! BitVec signed (arithmetic) shift right Smt symbol. -/
def bvashrSymbol : SmtSymbol := mkReservedSymbol "bvashr"

/-! BitVec bitwise or Smt symbol. -/
def bvorSymbol : SmtSymbol := mkReservedSymbol "bvor"

/-! BitVec bitwise and Smt symbol. -/
def bvandSymbol : SmtSymbol := mkReservedSymbol "bvand"

/-! BitVec bitwise not Smt symbol. -/
def bvnotSymbol : SmtSymbol := mkReservedSymbol "bvnot"

/-! BitVec bitwise nand Smt symbol. -/
def bvnandSymbol : SmtSymbol := mkReservedSymbol "bvnand"

/-! BitVec bitwise nor Smt symbol. -/
def bvnorSymbol : SmtSymbol := mkReservedSymbol "bvnor"

/-! BitVec bitwise xnor Smt symbol. -/
def bvxnorSymbol : SmtSymbol := mkReservedSymbol "bvxnor"

/-! BitVec concat Smt symbol. -/
def bvconcatSymbol : SmtSymbol := mkReservedSymbol "concat"

/-! BitVec zero extend Smt symbol. -/
def zeroExtendSymbol : SmtSymbol := mkReservedSymbol "zero_extend"

/-! BitVec sign extend Smt symbol. -/
def signExtendSymbol : SmtSymbol := mkReservedSymbol "sign_extend"

/-! BitVec rotate left Smt symbol. -/
def rotateLeftSymbol : SmtSymbol := mkReservedSymbol "rotate_left"

/-! BitVec rotate right Smt symbol. -/
def rotateRightSymbol : SmtSymbol := mkReservedSymbol "rotate_right"

/-! BitVec repeat Smt symbol. -/
def repeatSymbol : SmtSymbol := mkReservedSymbol "repeat"

/-! BitVec unsigned less or equal Smt symbol. -/
def bvuleSymbol : SmtSymbol := mkReservedSymbol "bvule"

/-! BitVec unsigned less than Smt symbol. -/
def bvultSymbol : SmtSymbol := mkReservedSymbol "bvult"

/-! BitVec unsigned greater or equal Smt symbol. -/
def bvugeSymbol : SmtSymbol := mkReservedSymbol "bvuge"

/-! BitVec unsigned greater than Smt symbol. -/
def bvugtSymbol : SmtSymbol := mkReservedSymbol "bvugt"

/-! BitVec signed less or equal Smt symbol. -/
def bvsleSymbol : SmtSymbol := mkReservedSymbol "bvsle"

/-! BitVec signed less than Smt symbol. -/
def bvsltSymbol : SmtSymbol := mkReservedSymbol "bvslt"

/-! BitVec signed greater or equal Smt symbol. -/
def bvsgeSymbol : SmtSymbol := mkReservedSymbol "bvsge"

/-! BitVec signed greater than Smt symbol. -/
def bvsgtSymbol : SmtSymbol := mkReservedSymbol "bvsgt"

/-! Integer to BitVec Smt symbol. -/
def int2bvSymbol : SmtSymbol := mkReservedSymbol "int2bv"


/-! ## Builtin Smt functions. -/

/-! Create an Smt application term with function name `nm` and parameters `args`. -/
def mkSmtAppN (nm : SmtQualifiedIdent) (args : Array SmtTerm) : SmtTerm := .AppTerm nm args

/-! Same as mkSmtAppN but accepts an Smt symbol as function name. -/
def mkSimpleSmtAppN (nm : SmtSymbol) (args : Array SmtTerm) : SmtTerm :=
  mkSmtAppN (.SimpleIdent nm) args

/-! Create an Equality Smt application -/
def eqSmt (op1 : SmtTerm) (op2 : SmtTerm) : SmtTerm :=
  mkSimpleSmtAppN eqSymbol #[op1, op2]

/-! Create an Boolean `not` Smt application -/
def notSmt (op : SmtTerm) : SmtTerm :=
  mkSimpleSmtAppN notSymbol #[op]

/-! Create an Boolean `and` Smt application -/
def andSmt (op1 : SmtTerm) (op2 : SmtTerm) : SmtTerm :=
  mkSimpleSmtAppN andSymbol #[op1, op2]

/-! Create an Boolean `or` Smt application -/
def orSmt (op1 : SmtTerm) (op2 : SmtTerm) : SmtTerm :=
  mkSimpleSmtAppN orSymbol #[op1, op2]

/-! Create an Implies Smt application -/
def impliesSmt (op1 : SmtTerm) (op2 : SmtTerm) : SmtTerm :=
  mkSimpleSmtAppN impSymbol #[op1, op2]

/-! Create an Integer addtion Smt application -/
def addSmt (op1 : SmtTerm) (op2 : SmtTerm) : SmtTerm :=
  mkSimpleSmtAppN addSymbol #[op1, op2]

/-! Create an Integer subtraction Smt application -/
def subSmt (op1 : SmtTerm) (op2 : SmtTerm) : SmtTerm :=
  mkSimpleSmtAppN subSymbol #[op1, op2]


/-! Create an Integer multiplication Smt application -/
def mulSmt (op1 : SmtTerm) (op2 : SmtTerm) : SmtTerm :=
  mkSimpleSmtAppN mulSymbol #[op1, op2]

/-! Create an Integer native division Smt application -/
def divSmt (op1 : SmtTerm) (op2 : SmtTerm) : SmtTerm :=
  mkSimpleSmtAppN divSymbol #[op1, op2]

/-! Create an Integer native modulo Smt application -/
def modSmt (op1 : SmtTerm) (op2 : SmtTerm) : SmtTerm :=
  mkSimpleSmtAppN modSymbol #[op1, op2]

/-! Create an Integer negation Smt application -/
def negSmt (op : SmtTerm) : SmtTerm :=
  mkSimpleSmtAppN subSymbol #[op]

/-! Create an Integer Euclidean division Smt application. -/
def edivSmt (op1 : SmtTerm) (op2 : SmtTerm) : SmtTerm :=
  mkSimpleSmtAppN edivSymbol #[op1, op2]

/-! Create an Integer Euclidean modulo Smt application. -/
def emodSmt (op1 : SmtTerm) (op2 : SmtTerm) : SmtTerm :=
  mkSimpleSmtAppN emodSymbol #[op1, op2]

/-! Create an Integer truncate division Smt application. -/
def tdivSmt (op1 : SmtTerm) (op2 : SmtTerm) : SmtTerm :=
  mkSimpleSmtAppN tdivSymbol #[op1, op2]

/-! Create an Integer truncate modulo Smt application. -/
def tmodSmt (op1 : SmtTerm) (op2 : SmtTerm) : SmtTerm :=
  mkSimpleSmtAppN tmodSymbol #[op1, op2]


/-! Create an Integer floor division Smt application. -/
def fdivSmt (op1 : SmtTerm) (op2 : SmtTerm) : SmtTerm :=
  mkSimpleSmtAppN fdivSymbol #[op1, op2]

/-! Create an Integer floor modulo Smt application. -/
def fmodSmt (op1 : SmtTerm) (op2 : SmtTerm) : SmtTerm :=
  mkSimpleSmtAppN fmodSymbol #[op1, op2]

/-! Create an Integer to Nat Smt conversion. -/
def toNatSmt (op : SmtTerm) : SmtTerm :=
  mkSimpleSmtAppN toNatSymbol #[op]

/-! Create a native Integer power Smt application. -/
def powSmt (op1 : SmtTerm) (op2 : SmtTerm) : SmtTerm :=
  mkSimpleSmtAppN toIntSymbol #[mkSimpleSmtAppN powSymbol #[op1, op2]]

/-! Create an Integer power Smt application. -/
def intPowSmt (op1 : SmtTerm) (op2 : SmtTerm) : SmtTerm :=
  mkSimpleSmtAppN intPowSymbol #[op1, op2]

/-! Create a Nat subtraction Smt application -/
def natSubSmt (op1 : SmtTerm) (op2 : SmtTerm) : SmtTerm :=
  mkSimpleSmtAppN natSubSymbol #[op1, op2]

/-! Create a Nat division Smt application.
    NOTE: This is an alias to Int.ediv at Smt level.
-/
def natDivSmt (op1 : SmtTerm) (op2 : SmtTerm) : SmtTerm :=
  edivSmt op1 op2

/-! Create a Nat modulo Smt application.
    NOTE: This is an alias to Int.emod at Smt level.
-/
def natModSmt (op1 : SmtTerm) (op2 : SmtTerm) : SmtTerm :=
  emodSmt op2 op1

/-! Create an Nat power Smt application. -/
def natPowSmt (op1 : SmtTerm) (op2 : SmtTerm) : SmtTerm :=
  mkSimpleSmtAppN natPowSymbol #[op1, op2]

/-! Create an Nat log2 Smt application. -/
def natLog2Smt (op : SmtTerm) : SmtTerm :=
  mkSimpleSmtAppN natLog2Symbol #[op]

/-! Create an Integer absolute Smt application. -/
def absSmt (op : SmtTerm) : SmtTerm :=
  mkSimpleSmtAppN absSymbol #[op]


/-! Create a less than Smt application. -/
def ltSmt (op1 : SmtTerm) (op2 : SmtTerm) : SmtTerm :=
  mkSimpleSmtAppN ltSymbol #[op1, op2]

/-! Create a less than or equal to Smt application. -/
def leqSmt (op1 : SmtTerm) (op2 : SmtTerm) : SmtTerm :=
  mkSimpleSmtAppN leqSymbol #[op1, op2]


/-! Create an if-then-else Smt application. -/
def iteSmt (c : SmtTerm) (t : SmtTerm) (e : SmtTerm) : SmtTerm :=
  mkSimpleSmtAppN iteSymbol #[c, t, e]

/-! Create a String less than Smt application. -/
def strLtSmt (op1 : SmtTerm) (op2 : SmtTerm) : SmtTerm :=
  mkSimpleSmtAppN strLtSymbol #[op1, op2]

/-! Create a String less than or equal to Smt application. -/
def strLeqSmt (op1 : SmtTerm) (op2 : SmtTerm) : SmtTerm :=
  mkSimpleSmtAppN strLeqSymbol #[op1, op2]

/-! Create a String append Smt application. -/
def strAppendSmt (op1 : SmtTerm) (op2 : SmtTerm) : SmtTerm :=
  mkSimpleSmtAppN strAppendSymbol #[op1, op2]

/-! Create a String replace Smt application. -/
def strReplaceSmt (s : SmtTerm) (src : SmtTerm) (dst : SmtTerm) : SmtTerm :=
  mkSimpleSmtAppN strReplaceSymbol #[s, src, dst]

/-! Create a String replace all Smt application. -/
def strReplaceAllSmt (s : SmtTerm) (src : SmtTerm) (dst : SmtTerm) : SmtTerm :=
  mkSimpleSmtAppN strReplaceAllSymbol #[s, src, dst]

/-! Create a String length Smt application. -/
def strLengthSmt (s : SmtTerm) : SmtTerm :=
  mkSimpleSmtAppN strLengthSymbol #[s]


/-! Create an as-array Smt application (i.e., converting a function to an array representation). -/
def asArraySmt (f : SmtQualifiedIdent) : SmtTerm :=
  mkSimpleSmtAppN underSymbol #[.SmtIdent (.SimpleIdent asArraySymbol), .SmtIdent f]

/-! Create a select Smt application (i.e., applying an fun array representation to its arguments). -/
def selectSmt (f : SmtTerm) (args : Array SmtTerm) : SmtTerm :=
  mkSimpleSmtAppN selectSymbol (#[f] ++ args)

/-! Return `true` Smt term. -/
def trueSmt : SmtTerm := .BoolTerm true

/-! Return `false` Smt term. -/
def falseSmt : SmtTerm := .BoolTerm false


/-- Decimal representation of `n`. Same result as `Nat.repr n`, whose cost is quadratic in
    the number of digits: here `n` is split around the powers `10 ^ (18 * 2 ^ k)`, so that
    large numerals benefit from fast big number division. -/
partial def natToDecimal (n : Nat) : String :=
  padded n (powers (10 ^ 18) 18 []) 0 ""

  where
    /-- `(10 ^ k, k)` for each splitting power not greater than `n`, largest first. -/
    powers (p : Nat) (k : Nat) (acc : List (Nat × Nat)) : List (Nat × Nat) :=
      if p > n then acc else powers (p * p) (2 * k) ((p, k) :: acc)

    /-- Append `m` to `acc`, with leading zeros up to `width` digits. -/
    padded (m : Nat) (ps : List (Nat × Nat)) (width : Nat) (acc : String) : String :=
      match ps with
      | [] =>
          let s := Nat.repr m
          acc.pushn '0' (width - s.length) ++ s
      | (p, k) :: ps =>
          if width == 0 && m < p then padded m ps 0 acc
          else padded (m % p) ps k (padded (m / p) ps (width - k) acc)


/-! Convert an Integer literal to an Smt representation. -/
def intLitSmt (n : Int) : SmtTerm :=
 match n with
 | Int.ofNat n => .NumTerm n
 | Int.negSucc n => negSmt (.NumTerm (Nat.add n 1))


/-! Convert an Nat literal to an Smt representation. -/
def natLitSmt (n : Nat) : SmtTerm := .NumTerm n

/-! Highest code point denotable in an Smt string.

    The Smt-Lib Unicode Strings theory fixes the string alphabet to
    "the set UC of all integers from 0x00000 to 0x2FFFF, representing the set of all code
    points for Unicode characters in Planes 0-2".
    Lean's `Char` ranges over the whole Unicode scalar range up to `0x10FFFF`, so not every
    Lean string is denotable -- see `escapeSmtStringLit`. -/
def maxSmtCodePoint : Nat := 0x2FFFF

/-! Escape a Lean string into the body of an Smt string literal.

    Two separate documents govern this, and only the first is the standard itself:

    * SMT-LIB Standard v2.6, §3.1 (Lexicon). A string literal is "any sequence of characters
      from ⟨printable_char⟩ or ⟨white_space_char⟩ delimited by the double quote character",
      where a ⟨printable_char⟩ is "any character from 32dec to 126dec (US-ASCII) and from
      128dec on". Its *only* escape sequence is `""`, denoting one `"`. The standard is
      explicit that the base language has no backslash escapes: within a literal the
      sequences `\n`, `\012`, `\x0A` and `\u0008` "are not escape sequences ... but regular
      sequences denoting their individual characters".

    * The Smt-Lib Unicode Strings theory (https://smt-lib.org/theories-UnicodeStrings.shtml,
      Tinelli/Barrett/Fontaine, 2020-02-01), published alongside the standard rather than in
      it, is what gives `\u{...}` its meaning. It recognises exactly `\ud₃d₂d₁d₀` and
      `\u{d₀}`..`\u{d₄d₃d₂d₁d₀}`, the five-digit form being restricted to `d₄ ∈ {0,1,2}` by
      the alphabet bound above. Every other backslash is taken literally.

    So `"` is doubled, `0x20`-`0x7E` is emitted verbatim, and everything else uses `\u{...}`.

    Characters from 128dec on would in fact be *lexically* legal verbatim, but §3.1 leaves the
    source encoding unspecified -- it "should be a compatible 8-bit extension of the 7-bit
    US-ASCII set, such as UTF-8" -- and z3 counts the raw UTF-8 bytes of such a character
    individually, turning a one-character Lean string into a multi-character Smt string.
    Escaping them removes the dependency on the encoding. Whitespace is likewise legal
    verbatim and escaped only for uniformity.

    The backslash is escaped as `\u{5c}` even though a lone backslash is legal, so that a Lean
    string containing the *text* `\u{41}` can never be re-read by the solver as the escape for
    `A`. Decoding is a single left-to-right pass with no rescanning, so `\u{5c}u{41}` denotes
    the six characters `\u{41}` as intended.

    Fails with the offending character when it is above `maxSmtCodePoint`: the theory has no
    such character and no escape denotes one, so there is nothing correct to emit. -/
private def escapeSmtStringLit (s : String) : Except Char String :=
  s.data.foldlM (init := "") (λ acc c =>
    let n := c.toNat
         if c == '"'             then .ok (acc ++ "\"\"")
    else if c == '\\'            then .ok (acc ++ "\\u{5c}")
    else if n ≥ 0x20 && n ≤ 0x7e then .ok (acc.push c)
    else if n ≤ maxSmtCodePoint  then .ok (acc ++ "\\u{" ++ (Nat.toDigits 16 n).asString ++ "}")
    else .error c
  )

/-! Convert a String literal to an Smt representation.
    Fails with the offending character when `s` holds one outside the Smt string alphabet. -/
def strLitSmt (s : String) : Except Char SmtTerm :=
  (escapeSmtStringLit s).map (λ body => .StrTerm s!"\"{body}\"")

/-! Create an Smt variable identifier. -/
def smtSimpleVarId (nm : SmtSymbol) : SmtTerm := .SmtIdent (.SimpleIdent nm)

/-! Create an Smt qualified variable identifier. -/
def smtQualifiedVarId (nm : SmtSymbol) (t : SortExpr) : SmtTerm :=
  .SmtIdent (.QualifiedIdent nm t)

/-! Create an e-matching pattern to be used for a forall or an exists Smt term. -/
def mkPattern (patterns : Array SmtTerm) : SmtAttribute := .Pattern patterns

/-! Create a debug annotation name for a forall/exists Smt term. -/
def mkQid (s : SmtSymbol) : SmtAttribute := .Qid s

/-! Annotate an Smt term with an optional list of attributes. -/
def annotateTerm (t : SmtTerm) (opt : Option (Array SmtAttribute)) : SmtTerm :=
  match opt with
  | none => t
  | some atts => .AnnotatedTerm t atts

/-! Associate an optional name `nm` to an Smt term. -/
def nameTerm (t : SmtTerm) (nm : Option String) : SmtTerm :=
  match nm with
  | none => t
  | some nmThm => .AnnotatedTerm t #[.Named (mkNormalSymbol nmThm)]

/-! Create a forall Smt Term, with quantifiers `vars` and body `b`.
    An optional theorem name `nmThm` can be provided as well as
    specific patterns to facilitate e-matching and debugging
    during solving.
-/
def mkForallTerm
  (nmThm : Option String) (vars : SortedVars)
  (b : SmtTerm) (att : Option (Array SmtAttribute)) : SmtTerm :=
  let bodyTerm := annotateTerm b att
  let forallTerm := .ForallTerm vars bodyTerm
  nameTerm forallTerm nmThm

/-! Create an existential Smt Term, with quantifiers `vars` and body `b`.
    An optional theorem name `nmThm` can be provided as well as
    specific patterns to facilitate e-matching and debugging
    during solving.
-/
def mkExistsTerm
  (nmThm : Option String) (vars : SortedVars)
  (b : SmtTerm) (att : Option (Array SmtAttribute)) : SmtTerm :=
  let bodyTerm := annotateTerm b att
  let existsTerm := .ExistsTerm vars bodyTerm
  nameTerm existsTerm nmThm

/-! Create a lambda Smt term with parameters `args` and body `b`. -/
def mkLambdaTerm (args : SortedVars) (b : SmtTerm) : SmtTerm := .LambdaTerm args b

/-! Create a let Smt term with bindings `binds` and body `b`. -/
def mkLetTerm (binds : Array (SmtSymbol × SmtTerm)) (b : SmtTerm) : SmtTerm :=
  .LetTerm binds b

/-! ## Helper functions. -/


/-! Append smt symbol `nm` with "_{s}". -/
def appendSymbol (nm : SmtSymbol) (s : String) : SmtSymbol :=
  match nm with
   | .ReservedSymbol str => mkReservedSymbol s!"{str}_{s}"
   | .NormalSymbol str => mkNormalSymbol s!"{str}_{s}"


/-! Return `true` when `t := BoolTerm true`.
    Otherwise `false`.
-/
def isTrueSmt (t : SmtTerm) : Bool :=
  match t with
  | .BoolTerm b => b
  | _ => false

/-! Return `true` when `t := AppTerm idt args`.
    Otherwise `false`.
-/
def isAppTerm (t : SmtTerm) : Bool :=
  match t with
  | .AppTerm .. => true
  | _ => false

/-! Determine if `t` is an equality Smt expression and return it's corresponding arguments.
    Otherwise return `none`.
-/
def eqSmt? (t : SmtTerm) : Option (SmtTerm × SmtTerm) :=
 match t with
 | .AppTerm (.SimpleIdent sym) args =>
     if sym == eqSymbol
     then (args[0]!, args[1]!)
     else none
 | _ => none

/-! Determine if `t` is a not Smt expression and return its corresponding argument.
    Otherwise return `none`.
-/
def notSmt? (t : SmtTerm) : Option SmtTerm :=
 match t with
 | .AppTerm (.SimpleIdent sym) args =>
     if sym == notSymbol
     then args[0]!
     else none
 | _ => none

/-! Return `true` when `t` corresponds to ParamSort with name `nm`.
   Otherwise `false`.
-/
def isParamSort (t : SortExpr) (sName : SmtSymbol) : Bool :=
  match t with
  | .ParamSort nm _ => nm == sName
  | .IndexSort ..
  | .SymbolSort _ => false

/-! Return the smt symbol associated to the given Smt qualified identifier.
-/
def getSymbol : SmtQualifiedIdent → SmtSymbol
 | .SimpleIdent nm => nm
 | .QualifiedIdent nm _ => nm

end Blaster.Smt
