/* Copyright 2009-2021 EPFL, Lausanne */

package stainless

import inox.{ DebugSection, Options, OptionValue }
import stainless.verification.optVCCache

object TestContext {

  /**
   * Create a context for testing purposes.
   *
   * Unless explicitely present in [[options]], the returned
   * context is set to use no VC cache, or with `-Dvc-cache=DIR`, the cache
   * of the directory `DIR` (see [[vcCacheDir]]).
   */
  def apply(options: Options): inox.Context = {
    val newOptions =
      if ((options.findOption(optVCCache)).isDefined) options
      else vcCacheDir(options) match {
        case Some(dir) => options + OptionValue(optVCCache)(true) + OptionValue(utils.Caches.optCacheDir)(dir)
        case None => options + OptionValue(optVCCache)(false)
      }
    inox.TestContext(newOptions)
  }

  private def vcCacheRoot: Option[String] = sys.props.get("vc-cache").filter(_.nonEmpty)

  /** Whether the tests run with `-Dvc-cache=DIR`, see [[vcCacheDir]]. */
  def vcCacheEnabled: Boolean = vcCacheRoot.isDefined

  /**
   * With `-Dvc-cache=DIR`, the directory of the VC cache of the tests run with
   * [[options]]: a subdirectory of `DIR` named by the hash of the options, as the
   * cache keys only depend on the VCs, so that a VC proven with some options
   * (another solver, say) isn't taken as proven with others.
   */
  def vcCacheDir(options: Options): Option[java.io.File] =
    vcCacheRoot.map { root =>
      val described = options.options
        .filterNot(o => o.optionDef == inox.Main.optFiles || o.optionDef == utils.Caches.optCacheDir)
        .map(_.toString).sorted.mkString("\n")
      val digest = java.security.MessageDigest.getInstance("SHA-256").digest(described.getBytes("UTF-8"))
      new java.io.File(root, java.util.HexFormat.of().formatHex(digest).take(16))
    }

  /**
   * Use for debug purposes.
   *
   * The returned context has a DefaultReporter.
   **/
  def debug(sections: Set[DebugSection] = Set.empty, options: Options = Options.empty): inox.Context = {
    val reporter = new stainless.DefaultReporter(sections)
    val ctx = apply(options)
    inox.Context(reporter, ctx.interruptManager, ctx.options, ctx.timers)
  }

  def empty: inox.Context = apply(Options.empty)

}


